/*
 * Rank-nullity transfer with coefficients at selectable unsigned byte precision, in a pair of
 * polynomial quotient rings. A state stores coefficients for y^j x^i
 * at offset j*nx+i. Each local edge operation touches disjoint groups.
 */
#include "grid_dyck_basis.hpp"
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>

#ifndef GRID_COEFFICIENT_BITS
#define GRID_COEFFICIENT_BITS 8
#endif
#if GRID_COEFFICIENT_BITS == 8
using Coef=std::uint8_t;
#elif GRID_COEFFICIENT_BITS == 16
using Coef=std::uint16_t;
#else
#error Choose 8 or 16 bits per coefficient.
#endif
struct Quotient {
    int degree;
    std::uint64_t mask;
    std::vector<int> taps;
    Quotient(int d,std::uint64_t m):degree(d),mask(m) {
        if(d<1 || d>256 || (d<64 && (m>>d))) throw std::runtime_error("invalid polynomial modulus");
        for(int j=0;j<std::min(64,d);++j) if((m>>j)&1) taps.push_back(j);
    }
};

struct Rings {
    Quotient x,y;
    size_t size() const {return size_t(x.degree)*y.degree;}
    void plus_x(Coef* dest,int oldX,int oldY) const {
        const int next=std::min(oldX+1,x.degree-1);
        for(int j=0;j<=oldY;++j) {
            auto v=dest+size_t(j)*x.degree;
            const Coef last=v[oldX];
            for(int i=next;i>0;--i) v[i]+=v[i-1];
            if(oldX==x.degree-1) for(int i:x.taps) v[i]-=last;
        }
    }
    void plus_y(Coef* dest,int oldX,int oldY,std::vector<Coef>& scratch) const {
        const int cols=oldX+1;
        const bool wraps=oldY==y.degree-1 && !y.taps.empty();
        if(wraps) std::copy_n(dest+size_t(oldY)*x.degree,cols,scratch.data());
        for(int j=std::min(oldY+1,y.degree-1);j>0;--j) {
            auto v=dest+size_t(j)*x.degree;
            for(int i=0;i<cols;++i) v[i]+=v[i-x.degree];
        }
        if(wraps) for(int j:y.taps) {
            auto v=dest+size_t(j)*x.degree;
            for(int i=0;i<cols;++i) v[i]-=scratch[i];
        }
    }
    void add(Coef* dst,const Coef* src,int hiX,int hiY) const {
        if(hiX==x.degree-1) {
            const size_t n=size_t(hiY+1)*x.degree;
            for(size_t j=0;j<n;++j) dst[j]+=src[j];
        } else {
            for(int j=0;j<=hiY;++j) {
                for(int i=0;i<=hiX;++i) dst[i]+=src[i];
                dst+=x.degree;src+=x.degree;
            }
        }
    }
    void copy(Coef* dst,const Coef* src,int hiX,int hiY) const {
        if(hiX==x.degree-1) std::copy_n(src,size_t(hiY+1)*x.degree,dst);
        else for(int j=0;j<=hiY;++j) {
            std::copy_n(src,hiX+1,dst);dst+=x.degree;src+=x.degree;
        }
    }
    void times_x(Coef* vec) const {
        for(int j=0;j<y.degree;++j) {
            auto v=vec+size_t(j)*x.degree;
            const Coef last=v[x.degree-1];
            std::move_backward(v,v+x.degree-1,v+x.degree);v[0]=0;
            for(int i:x.taps) v[i]-=last;
        }
    }
};

void sample(const Basis& b,const std::vector<Op>& ops,const Rings& ring,int threads,const std::string& path) {
    const size_t states=b.words.size(),stride=ring.size();
    const int nx=ring.x.degree,ny=ring.y.degree;
    if(stride>std::vector<Coef>().max_size()/states) throw std::length_error("state array");
    std::vector<Coef> a(states*stride);
    std::vector<std::uint8_t> active(states);
    active[0]=1;a[0]=1;
    int oldX=0,oldY=0;
    auto step=[&](const Op& op,bool xStep) {
        auto work=[&](size_t first,size_t last) {
            std::vector<Coef> scratch(nx);
            for(size_t g=first;g<last;++g) {
                const Id id=op.target[g];
                Coef* dst=a.data()+size_t(id)*stride;
                bool live=active[id];
                if(live) {
                    if(xStep) ring.plus_x(dst,oldX,oldY);
                    else ring.plus_y(dst,oldX,oldY,scratch);
                }
                for(Id k=op.offset[g];k<op.offset[g+1];++k) {
                    const Id srcId=op.source[k];
                    if(!active[srcId]) continue;
                    const Coef* src=a.data()+size_t(srcId)*stride;
                    if(live) ring.add(dst,src,oldX,oldY);
                    else {ring.copy(dst,src,oldX,oldY);live=true;}
                }
                active[id]=live;
            }
        };
        std::vector<std::thread> jobs;
        for(int t=1;t<threads;++t)jobs.emplace_back(work,op.target.size()*t/threads,op.target.size()*(t+1)/threads);
        work(0,op.target.size()/threads);
        for(auto& t:jobs)t.join();
        if(xStep) oldX=std::min(nx-1,oldX+1);
        else oldY=std::min(ny-1,oldY+1);
    };
    for(int row=0;row<b.n;++row) {
        if(row) for(int k=0;k<b.n;++k) step(ops[2*k],true);
        for(int k=0;k<b.n-1;++k) step(ops[2*k+1],false);
        std::cerr<<b.n<<" "<<nx<<" "<<ring.x.mask<<" "<<ny<<" "<<ring.y.mask<<" row "<<row+1<<"/"<<b.n<<"\n";
    }
    std::vector<Coef> bins(size_t(b.n+1)*stride);
    for(size_t i=0;i<states;++i) if(active[i]) {
        int c=std::popcount(b.words[i]&UINT32_C(0xaaaaaaaa));
        ring.add(bins.data()+size_t(c)*stride,a.data()+i*stride,oldX,oldY);
    }
    std::vector<Coef> result(stride);
    for(int c=b.n;c>=1;--c) {
        ring.times_x(result.data());
        ring.add(result.data(),bins.data()+size_t(c)*stride,nx-1,ny-1);
    }
    std::ofstream out(path+".tmp");
    out<<b.n<<" "<<nx<<" "<<ring.x.mask<<" "<<ny<<" "<<ring.y.mask<<"\n";
    for(int j=0;j<ny;++j) {
        for(int i=0;i<nx;++i) out<<std::hex<<unsigned(result[size_t(j)*nx+i])<<(i+1==nx?'\n':' ');
    }
    out.close();
    if(!out || std::rename((path+".tmp").c_str(),path.c_str())) throw std::runtime_error("could not write result");
}

int main(int argc,char** argv) {
    if(argc<8 || (argc-6)%2) {std::cerr<<"usage: grid_modular_polynomial n nx ny threads prefix xmask ymask [xmask ymask]...\n";return 2;}
    const int n=std::stoi(argv[1]),nx=std::stoi(argv[2]),ny=std::stoi(argv[3]),threads=std::stoi(argv[4]);
    if(n<1 || n>16 || threads<1 || threads>32) return 2;
    const std::string prefix=argv[5];
    Basis basis(n);
    auto ops=local_operators(basis);
    for(int i=6;i<argc;i+=2) {
        const auto a=std::stoull(argv[i]),b=std::stoull(argv[i+1]);
        if(std::ifstream("quota-stop")) return 3;
        if(const char* high=std::getenv("GRID_HIGHER_PRECISION")) {
            std::string known=std::string(high)+"/r-"+std::to_string(a)+"-"+std::to_string(b)+".txt";
            if(std::ifstream(known)) continue;
        }
        Rings rings{Quotient(nx,a),Quotient(ny,b)};
        sample(basis,ops,rings,threads,prefix+std::to_string(a)+"-"+std::to_string(b)+".txt");
    }
}
