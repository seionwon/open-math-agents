/*
 * Recover a full univariate slice of the open-square-grid Tutte polynomial
 * at any fixed signed small integer coordinate. Arithmetic is cyclic in
 * whole GMP limbs. The corresponding Python program recovers signed digits.
 */
#include "grid_dyck_basis.hpp"
#include <gmpxx.h>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>

using Limb=mp_limb_t;
static_assert(sizeof(Limb)==8 && GMP_NAIL_BITS==0);

class Cyclic {
    int length;
    void wrap(Limb* p,Limb carry) const {
        while(carry) carry=mpn_add_1(p,p,length,carry);
    }
public:
    explicit Cyclic(int limbs) : length(limbs) {}
    void add(Limb* dst,const Limb* src) const { wrap(dst,mpn_add_n(dst,dst,src,length)); }
    void scale(Limb* data,int k) const {
        if(k==1) return;
        if(k!= -1) wrap(data,mpn_mul_1(data,data,length,Limb(std::abs(k))));
        if(k<0) mpn_com(data,data,length);
    }
    void rotate(Limb* dst,const Limb* src,int words) const {
        const int d=words%length;
        std::memcpy(dst+d,src,sizeof(Limb)*(length-d));
        std::memcpy(dst,src+(length-d),sizeof(Limb)*d);
    }
    mpz_class integer(const Limb* p) const {
        mpz_class x;
        mpz_import(x.get_mpz_t(),length,-1,sizeof(Limb),0,0,p);
        return x;
    }
};

void sample(const Basis& basis,const std::vector<Op>& ops,bool variableX,int fixed,
            int words,int length,int threads,const std::string& path) {
    const int side=basis.n;
    const size_t states=basis.words.size();
    const Cyclic ring(length);
    std::vector<Limb> data(states*size_t(length));
    std::vector<std::uint8_t> active(states);
    data[0]=1;active[0]=1;
    auto step=[&](const Op& op,bool vertical) {
        const bool variable=(variableX==vertical);
        auto work=[&](size_t first,size_t last) {
            std::vector<Limb> temp(length);
            for(size_t g=first;g<last;++g) {
                const Id id=op.target[g];
                Limb* dst=data.data()+size_t(id)*length;
                bool live=active[id];
                if(live && variable) {
                    ring.rotate(temp.data(),dst,words);
                    ring.add(dst,temp.data());
                } else if(live) {
                    if(fixed==0) live=false;
                    else ring.scale(dst,fixed);
                }
                for(Id j=op.offset[g];j<op.offset[g+1];++j) {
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
        std::vector<std::thread> worker;
        for(int t=1;t<threads;++t) worker.emplace_back(work,op.target.size()*t/threads,op.target.size()*(t+1)/threads);
        work(0,op.target.size()/threads);
        for(auto& t:worker) t.join();
    };
    for(int row=0;row<side;++row) {
        if(row) for(int j=0;j<side;++j) step(ops[2*j],true);
        for(int j=0;j<side-1;++j) step(ops[2*j+1],false);
        std::cerr<<side<<" "<<(variableX?"x":"y")<<" fixed "<<fixed<<" L="<<length<<" row "<<row+1<<"/"<<side<<"\n";
    }
    std::vector<Limb> bins(size_t(side+1)*length);
    for(Id i=0;i<states;++i) if(active[i]) {
        int c=std::popcount(basis.words[i]&UINT32_C(0xaaaaaaaa));
        ring.add(bins.data()+size_t(c)*length,data.data()+size_t(i)*length);
    }
    const mpz_class modulus=(mpz_class(1)<<(64*length))-1;
    const mpz_class close=variableX ? mpz_class(mpz_class(1)<<(64*words)) : mpz_class(fixed-1);
    mpz_class total=0;
    for(int c=side;c>=1;--c) {
        total*=close;
        total+=ring.integer(bins.data()+size_t(c)*length);
        mpz_mod(total.get_mpz_t(),total.get_mpz_t(),modulus.get_mpz_t());
    }
    std::ofstream out(path+".tmp");
    out<<side<<" "<<(variableX?"x":"y")<<" "<<fixed<<" "<<(64*words)<<" "<<length<<"\n";
    out<<total.get_str(16)<<"\n";
    out.close();
    if(!out || std::rename((path+".tmp").c_str(),path.c_str())) throw std::runtime_error("cannot publish residue");
}

int main(int argc,char** argv) {
    if(argc<7) {std::cerr<<"usage: grid_general_slice side x|y fixed threads output_prefix L...\n";return 2;}
    const int n=std::stoi(argv[1]),coordinate=std::stoi(argv[3]),threads=std::stoi(argv[4]);
    const std::string axis=argv[2],prefix=argv[5];
    if(n<1 || n>16 || (axis!="x" && axis!="y") || coordinate < -1000000 || coordinate>1000000 ||
       threads<1 || threads>32) return 2;
    const bool variableX=axis=="x";
    const int e=2*n*(n-1),other=variableX ? (n-1)*(n-1):n*n-1;
    const unsigned weight=unsigned(std::max(1,std::abs(coordinate-1)));
    const int words=(e+other*std::bit_width(weight-1)+2+63)/64;
    std::vector<int> lengths;
    for(int i=6;i<argc;++i) {
        const int l=std::stoi(argv[i]);
        if(l<2 || l>20000) return 2;
        lengths.push_back(l);
    }
    const Basis basis(n);
    const auto ops=local_operators(basis);
    for(int l:lengths) sample(basis,ops,variableX,coordinate,words,l,threads,prefix+std::to_string(l)+".hex");
}
