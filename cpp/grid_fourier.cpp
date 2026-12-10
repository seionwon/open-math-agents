/*
 * Exact folded rank-nullity transfer for a square grid with free boundaries.
 * The Dyck-word basis is shared with the grid_points.cpp algorithm. All
 * live input to one group is disjoint from every other group at that step.
 * Build with C++20 and GMP. See grid_fourier_decode.py for reconstruction.
 */
#include <gmpxx.h>
#include <algorithm>
#include <bit>
#include <array>
#include <string>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <thread>
#include <vector>

#include "grid_dyck_basis.hpp"

struct Fermat {
    mp_bitcnt_t bits;
    // Both tdiv divisions truncate toward zero, including for negative inputs.
    void reduce(mpz_ptr z,mpz_ptr high) const {
        if (mpz_sizeinbase(z,2)<=bits) return;
        mpz_tdiv_q_2exp(high,z,bits);
        mpz_tdiv_r_2exp(z,z,bits);
        mpz_sub(z,z,high);
        assert(mpz_sizeinbase(z,2)<=bits);
    }
};

struct Shape {
    int side,fold,terms,period,digit;
    mp_bitcnt_t exponent;
    Shape(int n,int l):side(n),fold(l) {
        terms=((n-1)*(n-1))/l+1;
        period=1;
        while(period<terms) period*=2;
        digit=((2*n*(n-1)+1+63)/64)*64;
        auto multiple=static_cast<mp_bitcnt_t>(64*std::max(1,period/2));
        exponent=(mp_bitcnt_t(n*n*digit)+multiple-1)/multiple*multiple;
    }
    int reverse(int j) const {
        int e=0;
        for(int n=period;n>1;n/=2){e=2*e+(j&1);j/=2;}
        return e;
    }
};

void sample(const Shape& shape,const Basis& basis,const std::vector<Op>& ops,
            int ordinal,int threads,const std::string& path) {
    const int w=shape.side,l=shape.fold;
    int index=shape.reverse(ordinal);
    const mp_bitcnt_t raw=2*shape.exponent*index/shape.period;
    const bool negative=raw>=shape.exponent;
    const mp_bitcnt_t shift=raw%shape.exponent;
    const Fermat ring{shape.exponent};
    std::vector<mpz_class> coeff(basis.words.size()*l);
    coeff[0]=1;
    auto step=[&](const Op& op,bool vertical) {
        auto range=[&](size_t first,size_t last) {
            mpz_class temp,high;
            for (size_t k=first;k<last;++k) {
                mpz_class* t=&coeff[size_t(op.target[k])*l];
                if (vertical) {
                    for(int j=0;j<l;++j) if(mpz_sgn(t[j].get_mpz_t())) {
                        mpz_mul_2exp(temp.get_mpz_t(),t[j].get_mpz_t(),shape.digit);
                        ring.reduce(temp.get_mpz_t(),high.get_mpz_t());
                        mpz_add(t[j].get_mpz_t(),t[j].get_mpz_t(),temp.get_mpz_t());
                    }
                } else {
                    mpz_mul_2exp(temp.get_mpz_t(),t[l-1].get_mpz_t(),shift);
                    ring.reduce(temp.get_mpz_t(),high.get_mpz_t());
                    for(int j=l-1;j>0;--j) mpz_add(t[j].get_mpz_t(),t[j].get_mpz_t(),t[j-1].get_mpz_t());
                    if(negative) mpz_sub(t[0].get_mpz_t(),t[0].get_mpz_t(),temp.get_mpz_t());
                    else mpz_add(t[0].get_mpz_t(),t[0].get_mpz_t(),temp.get_mpz_t());
                }
                for(Id n=op.offset[k];n<op.offset[k+1];++n) {
                    const mpz_class* p=&coeff[size_t(op.source[n])*l];
                    for(int j=0;j<l;++j) if(mpz_sgn(p[j].get_mpz_t()))
                        mpz_add(t[j].get_mpz_t(),t[j].get_mpz_t(),p[j].get_mpz_t());
                }
                for(int j=0;j<l;++j) ring.reduce(t[j].get_mpz_t(),high.get_mpz_t());
            }
        };
        std::vector<std::thread> workers;
        for(int k=1;k<threads;++k)workers.emplace_back(range,op.target.size()*k/threads,op.target.size()*(k+1)/threads);
        range(0,op.target.size()/threads);
        for(auto& worker:workers)worker.join();
    };
    for(int row=0;row<w;++row) {
        if(row) for(int j=0;j<w;++j)step(ops[2*j],true);
        for(int j=0;j<w-1;++j) step(ops[2*j+1],false);
        std::cerr<<"side "<<w<<" sample "<<ordinal<<" row "<<row+1<<"/"<<w<<std::endl;
    }
    std::vector<mpz_class> total(l);
    mpz_class shifted,high;
    for(Id i=0;i<basis.words.size();++i) {
        int blocks=std::popcount(basis.words[i]&UINT32_C(0xaaaaaaaa));
        for(int j=0;j<l;++j) {
            auto& x=coeff[size_t(i)*l+j];
            mpz_mul_2exp(shifted.get_mpz_t(),x.get_mpz_t(),(blocks-1)*shape.digit);
            mpz_add(total[j].get_mpz_t(),total[j].get_mpz_t(),shifted.get_mpz_t());
        }
    }
    // The final sum has at most Catalan(w) times an extra w packed digits.
    std::ofstream out(path+".tmp");
    out<<w<<" "<<l<<" "<<shape.period<<" "<<index<<" "<<shape.digit<<" "<<shape.exponent<<"\n";
    for(auto& z:total) {
        ring.reduce(z.get_mpz_t(),high.get_mpz_t());
        out<<z.get_str(16)<<"\n";
    }
    out.close();
    if(!out || std::rename((path+".tmp").c_str(),path.c_str())!=0)
        throw std::runtime_error("could not publish the completed sample");
}

int main(int argc,char** argv) {
    if(argc!=7) {
        std::cerr<<"usage: grid_fourier side fold first_ordinal last_ordinal threads output_prefix\n";
        return 2;
    }
    int n=std::stoi(argv[1]),l=std::stoi(argv[2]),first=std::stoi(argv[3]),
        last=std::stoi(argv[4]),nt=std::stoi(argv[5]);
    if(n<1 || n>16 || l<1 || l>32 || nt<1 || nt>32) return 2;
    const Shape s(n,l);
    if(first<0 || first>last || last>=s.period) return 2;
    const Basis b(n);
    const auto ops=local_operators(b);
    for(int j=first;j<=last;++j) sample(s,b,ops,j,nt,std::string(argv[6])+std::to_string(j)+".hex");
    return 0;
}
