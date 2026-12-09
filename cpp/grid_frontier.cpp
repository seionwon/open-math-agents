/*
 * Exact rank-nullity transfer on the open rectangular grid.
 * Requires GMP. Output is the GMP integer in hexadecimal, packed as described
 * in the companion Python driver. No floating point is used for coefficients.
 */
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
using Id = std::uint32_t;

int label(Word w, int i) { return (w >> (4*i)) & 15; }
Word set_label(Word w, int i, int x) {
    return (w & ~(Word(15) << (4*i))) | (Word(x) << (4*i));
}

Word transition(Word w, int op, int width) {
    if (op < width-1) {
        int a=label(w,op), b=label(w,op+1);
        if (a==b) return w;
        if (a>b) std::swap(a,b);
        for (int i=0;i<width;i++) if (label(w,i)==b) w=set_label(w,i,a);
    } else {
        int i=op-(width-1), a=label(w,i);
        if (a==i) {
            int b=i+1;
            while (b<width && label(w,b)!=a) ++b;
            if (b==width) return w;
            for (int k=b;k<width;k++) if (label(w,k)==a) w=set_label(w,k,b);
        } else w=set_label(w,i,i);
    }
    return w;
}

struct Operator {
    std::vector<Id> targets, offsets, sources;
};

int main(int argc,char** argv) {
    if (argc!=8) {
        std::cerr<<"usage: grid_frontier width height block fold digit_bits threads output.hex\n";
        return 2;
    }
    int w=std::stoi(argv[1]), h=std::stoi(argv[2]), block=std::stoi(argv[3]);
    int fold=std::stoi(argv[4]), bits=std::stoi(argv[5]), threads=std::stoi(argv[6]);
    if (w<1 || w>16 || h<1 || fold<0 || block<1 || threads<1 || bits<1) return 2;
    int n=w*h, clouds=(w-1)*(h-1), edges=2*w*h-w-h;
    if (fold==0 && block<=clouds) return 2;
    int extra=0;
    for (unsigned j=std::max(1,fold)-1;j;j>>=1) ++extra;
    if (bits<=edges+extra*(clouds/block)) return 2;
    const mp_bitcnt_t row=mp_bitcnt_t(bits)*(n+1), cap=row*block;
    Word singles=0;
    for (int i=0;i<w;i++) singles=set_label(singles,i,i);
    std::vector<Word> states{singles};
    std::unordered_map<Word,Id> ids{{singles,0}};
    for (size_t k=0;k<states.size();k++) {
        Word s=states[k];
        for (int op=0;op<2*w-1;op++) {
            Word t=transition(s,op,w);
            if (ids.emplace(t,static_cast<Id>(states.size())).second) states.push_back(t);
        }
    }
    std::vector<Operator> ops(2*w-1);
    for (int op=0;op<2*w-1;op++) {
        Operator& table=ops[op];
        std::vector<Id> count(states.size(),0), dest(states.size()), loc(states.size());
        for (Id i=0;i<states.size();++i) {
            Id j=ids.at(transition(states[i],op,w)); dest[i]=j;
            if (i!=j) ++count[j];
        }
        table.offsets.push_back(0);
        for (Id i=0;i<states.size();++i) if (dest[i]==i) {
            table.targets.push_back(i);
            loc[i]=table.offsets.back();
            table.offsets.push_back(loc[i]+count[i]);
        }
        table.sources.resize(table.offsets.back());
        for (Id i=0;i<states.size();++i) if (dest[i]!=i) table.sources[loc[dest[i]]++]=i;
    }
    ids.clear(); ids.rehash(0);
    std::vector<mpz_class> value(states.size());
    value[0]=1;
    auto step=[&](int op) {
        const auto& tab=ops[op];
        bool horizontal=op<w-1;
        auto run=[&](size_t begin,size_t end) {
            mpz_class shifted, wrapped;
            for (size_t k=begin;k<end;k++) {
                mpz_ptr dst=value[tab.targets[k]].get_mpz_t();
                if (mpz_sgn(dst)) {
                    mpz_mul_2exp(shifted.get_mpz_t(),dst,horizontal ? row : bits);
                    if (horizontal && fold && mpz_sizeinbase(shifted.get_mpz_t(),2)>cap) {
                        mpz_fdiv_q_2exp(wrapped.get_mpz_t(),shifted.get_mpz_t(),cap);
                        mpz_fdiv_r_2exp(shifted.get_mpz_t(),shifted.get_mpz_t(),cap);
                        mpz_addmul_ui(shifted.get_mpz_t(),wrapped.get_mpz_t(),fold);
                    }
                    mpz_add(dst,dst,shifted.get_mpz_t());
                }
                for (Id j=tab.offsets[k];j<tab.offsets[k+1];j++) {
                    mpz_srcptr src=value[tab.sources[j]].get_mpz_t();
                    if (mpz_sgn(src)) mpz_add(dst,dst,src);
                }
            }
        };
        std::vector<std::thread> pool;
        for (int t=1;t<threads;t++) pool.emplace_back(run,tab.targets.size()*t/threads,tab.targets.size()*(t+1)/threads);
        run(0,tab.targets.size()/threads);
        for (auto& thread:pool) thread.join();
    };
    for (int y=0;y<h;y++) {
        if (y) for (int i=0;i<w;i++) step(w-1+i);
        for (int i=0;i<w-1;i++) step(i);
        std::cerr<<"row "<<y+1<<"/"<<h<<" states "<<states.size()<<"\n";
    }
    mpz_class total=0, shifted;
    for (Id i=0;i<states.size();++i) {
        unsigned components=0;
        for (int j=0;j<w;j++) components+=label(states[i],j)==j;
        mpz_mul_2exp(shifted.get_mpz_t(),value[i].get_mpz_t(),mp_bitcnt_t(bits)*(components-1));
        total+=shifted;
    }
    std::ofstream dest(argv[7]); dest<<total.get_str(16)<<"\n";
    if (!dest) return 1;
}
