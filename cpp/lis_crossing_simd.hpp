#pragma once
// Mirror symmetry and reversal at the middle level of the exact two-sided transfer.
#include "lis_crossing_profiles.hpp"
#include <atomic>
#include <filesystem>
#include <fstream>
#include <string>
#include <thread>
#if defined(__aarch64__)
#include <arm_neon.h>
#endif

using Vec = unsigned char __attribute__((vector_size(16)));
struct Packed {Vec low[2]{},high[2]{};};
static unsigned maximum(Vec v) {
#if defined(__aarch64__)
    return vmaxvq_u8(v);
#else
    unsigned top=0;for(unsigned i=0;i<16;++i)top=std::max(top,unsigned(v[i]));return top;
#endif
}
static Vec vmax(Vec a,Vec b) {
#if defined(__aarch64__)
    return vmaxq_u8(a,b);
#else
    Vec out{};for(unsigned i=0;i<16;++i)out[i]=std::max(a[i],b[i]);return out;
#endif
}
static std::vector<Packed> pack(const Family& fam,Mask subset,unsigned n) {
    auto values=place(fam,subset);
    std::vector<Packed> packed(values.size());
    for(size_t z=0;z<values.size();++z) {
        auto [l,h]=values[z]; unsigned left=0,right=std::popcount(h);
        for(unsigned c=0;c<=n;++c) {
            packed[z].low[c/16][c%16]=left;packed[z].high[c/16][c%16]=right;
            left+=(l>>c)&1;right-=(h>>c)&1;
        }
    }
    return packed;
}
template<bool Wide> static bool hit(const Packed& a,const Packed& b) {
    Vec i=a.low[0]+b.high[0],d=a.high[0]+b.low[0],v=i+d;
    if constexpr(Wide) {
        Vec j=a.low[1]+b.high[1],e=a.high[1]+b.low[1];
        v=vmax(v,j+e);i=vmax(i,j);d=vmax(d,e);
    }
    return maximum(v)==maximum(i)+maximum(d);
}
template<class Small,bool Wide> static void screen(std::vector<Small>& data,
        const std::vector<Packed>& left,const std::vector<Packed>& right) {
    for(size_t i=0;i<left.size();++i) {
        Small* row=data.data()+i*right.size();
        for(size_t j=0;j<right.size();++j)if(hit<Wide>(left[i],right[j]))row[j]=0;
    }
}
