/*
 * Connected spanning subgraphs and spanning forests of open square grids.
 * Evaluate the rank-nullity polynomial at (0,2^b) or (2^b,0), modulo
 * 2^(64 L)-1. All arithmetic inside the transfer uses 64-bit GMP limbs.
 * See grid_slices_decode.py for reconstruction from the pairwise coprime
 * repunit factors of the different moduli.
 */
#include "grid_dyck_basis.hpp"
#include <gmpxx.h>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <thread>

using Limb = mp_limb_t;
static_assert(sizeof(Limb)==8 && GMP_NAIL_BITS==0);

enum class Kind { connected, forests };

class CyclicLimbs {
public:
    explicit CyclicLimbs(int length) : length_(length) {}

    void add(Limb* dst, const Limb* src) const {
        Limb carry=mpn_add_n(dst,dst,src,length_);
        while (carry) carry=mpn_add_1(dst,dst,length_,carry);
    }

    void rotated(Limb* dst,const Limb* src,int words) const {
        const int offset=words%length_;
        std::memcpy(dst+offset,src,sizeof(Limb)*(length_-offset));
        std::memcpy(dst,src+(length_-offset),sizeof(Limb)*offset);
    }

    mpz_class value(const Limb* src) const {
        mpz_class result,modulus=1;
        mpz_mul_2exp(modulus.get_mpz_t(),modulus.get_mpz_t(),64*length_);
        modulus-=1;
        mpz_import(result.get_mpz_t(),length_,-1,sizeof(Limb),0,0,src);
        return result%modulus;
    }
private:
    int length_;
};

void evaluate(const Basis& basis,const std::vector<Op>& ops,Kind kind,
              int length,int threads,const std::string& filename) {
    const int side=basis.n;
    const int digitWords=(2*side*(side-1)+1+63)/64;
    const size_t states=basis.words.size();
    const CyclicLimbs ring(length);
    std::vector<Limb> data(states*size_t(length));
    std::vector<std::uint8_t> active(states);
    data[0]=1;
    active[0]=1;

    auto step=[&](const Op& op,bool vertical) {
        const bool variable=vertical==(kind==Kind::forests);
        auto segment=[&](size_t first,size_t last) {
            std::vector<Limb> temp(length);
            for(size_t group=first;group<last;group++) {
                const Id id=op.target[group];
                Limb* dst=data.data()+size_t(id)*length;
                bool live=active[id];
                if(live && variable) {
                    ring.rotated(temp.data(),dst,digitWords);
                    ring.add(dst,temp.data());
                }
                for(Id j=op.offset[group];j<op.offset[group+1];j++) {
                    const Id source=op.source[j];
                    if(!active[source]) continue;
                    const Limb* src=data.data()+size_t(source)*length;
                    if(live) ring.add(dst,src);
                    else {
                        std::memcpy(dst,src,sizeof(Limb)*length);
                        live=true;
                    }
                }
                active[id]=live;
            }
        };
        std::vector<std::thread> workers;
        for(int t=1;t<threads;t++)
            workers.emplace_back(segment,op.target.size()*t/threads,op.target.size()*(t+1)/threads);
        segment(0,op.target.size()/threads);
        for(auto& worker:workers) worker.join();
    };
    for(int row=0;row<side;row++) {
        if(row) for(int j=0;j<side;j++) step(ops[2*j],true);
        for(int j=0;j<side-1;j++) step(ops[2*j+1],false);
        std::cerr<<side<<" "<<(kind==Kind::forests?"forests":"connected")<<" "<<length
                 <<" row "<<row+1<<"/"<<side<<"\n";
    }
    std::vector<Limb> total(length),temp(length);
    for(Id i=0;i<states;i++) {
        if(!active[i]) continue;
        const int components=std::popcount(basis.words[i]&UINT32_C(0xaaaaaaaa));
        const Limb* src=data.data()+size_t(i)*length;
        if(components==1) ring.add(total.data(),src);
        else if(kind==Kind::forests) {
            ring.rotated(temp.data(),src,(components-1)*digitWords);
            ring.add(total.data(),temp.data());
        }
    }
    std::ofstream output(filename+".tmp");
    output<<side<<" "<<(kind==Kind::forests?"forests":"connected")<<" "<<64*digitWords<<" "<<length<<"\n";
    output<<ring.value(total.data()).get_str(16)<<"\n";
    output.close();
    if(!output || std::rename((filename+".tmp").c_str(),filename.c_str()))
        throw std::runtime_error("could not write the residue");
}

int main(int argc,char** argv) {
    if(argc<6) {
        std::cerr<<"usage: grid_slices side connected|forests threads output_prefix L...\n";
        return 2;
    }
    const int side=std::stoi(argv[1]),threads=std::stoi(argv[3]);
    const std::string mode=argv[2],prefix=argv[4];
    if(side<1 || side>16 || threads<1 || threads>32 || (mode!="connected" && mode!="forests"))
        return 2;
    std::vector<int> lengths;
    for(int i=5;i<argc;i++) {
        int l=std::stoi(argv[i]);
        if(l<2 || l>20000) return 2;
        lengths.push_back(l);
    }
    const Basis basis(side);
    const auto ops=local_operators(basis);
    for(int l:lengths) evaluate(basis,ops,mode=="forests"?Kind::forests:Kind::connected,
                               l,threads,prefix+std::to_string(l)+".hex");
}
