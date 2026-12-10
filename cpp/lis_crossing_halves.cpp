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

template<class Small> static Count calculate(unsigned n,unsigned threads,bool audit) {
    const unsigned half=n/2;
    Mask full=(Mask(1)<<n)-1;
    auto family=profile_families(n);
    std::vector<Mask> mirror(full+1);
    for(Mask s=0;s<=full;++s)mirror[s]=reflect_mask(s,n);
    std::vector<std::vector<Small>> table(full+1);
    for(unsigned k=0;k<=half;++k) {
        unsigned t=n-k;
        std::vector<Mask> jobs;
        for(Mask s=0;s<=full;++s)if(s<=mirror[s] && unsigned(std::popcount(s))==k)jobs.push_back(s);
        std::vector<std::atomic<unsigned>> readers(full+1);
        for(Mask s:jobs)for(Mask rest=s;rest;rest&=rest-1) {
            Mask pred=s^(rest&-rest);
            ++readers[std::min(pred,mirror[pred])];
        }
        std::atomic<size_t> index{0};
        auto work=[&]() {
            for(;;) {
                size_t at=index.fetch_add(1); if(at>=jobs.size())break;
                Mask s=jobs[at],avail=full^s;
                size_t nl=family[k].values.size(),nr=family[t].values.size();
                auto& dst=table[s];dst.assign(nl*nr,k?0:1);
                for(Mask rest=s;rest;rest&=rest-1) {
                    Mask x=rest&-rest,prev=s^x;
                    const bool flip=mirror[prev]<prev;
                    const Mask predecessor=flip?mirror[prev]:prev;
                    const auto& src=table[predecessor];
                    const auto& nextLeft=family[k-1].insert[std::popcount(prev&(x-1))];
                    const auto& oldRight=family[t].insert[std::popcount(avail&(x-1))];
                    const size_t width=family[t+1].values.size();
                    std::vector<unsigned> reflected;
                    if(flip) {
                        reflected.reserve(oldRight.size());
                        for(unsigned u:oldRight)reflected.push_back(family[t+1].reflection[u]);
                    }
                    const auto& cols=flip?reflected:oldRight;
                    for(unsigned i=0;i<nextLeft.size();++i) {
                        const Small* old=src.data()+size_t(flip?family[k-1].reflection[i]:i)*width;
                        Small* dest=dst.data()+size_t(nextLeft[i])*nr;
                        for(size_t j=0;j<nr;++j)dest[j]+=old[cols[j]];
                    }
                    if(readers[predecessor].fetch_sub(1)==1)std::vector<Small>().swap(table[predecessor]);
                }
                if(!audit) {
                    auto l=pack(family[k],s,n),r=pack(family[t],avail,n);
                    if(n<16)screen<Small,false>(dst,l,r);
                    else screen<Small,true>(dst,l,r);
                }
            }
        };
        std::vector<std::thread> pool;
        for(unsigned j=1;j<threads;++j)pool.emplace_back(work);
        work();for(auto& p:pool)p.join();
        if(k)for(Mask s=0;s<=full;++s)if(unsigned(std::popcount(s))==k-1)std::vector<Small>().swap(table[s]);
        std::cerr<<"finished prefix length "<<k<<"/"<<half<<" ("<<jobs.size()<<" subsets)\n";
        if(std::filesystem::exists("quota-stop"))throw std::runtime_error("stopping point reached");
    }
    Count failures=0;
    const size_t small=family[half].values.size(),big=family[n-half].values.size();
    for(Mask s=0;s<=full;++s) {
        if(s>mirror[s] || unsigned(std::popcount(s))!=half)continue;
        const auto& left=table[s];const Count frequency=s==mirror[s]?1:2;
        Count local=0;
        if(2*half==n) {
            Mask t=full^s;bool flip=mirror[t]<t;const auto& right=table[flip?mirror[t]:t];
            for(unsigned i=0;i<small;++i)for(unsigned j=0;j<small;++j) {
                size_t ri=flip?family[half].reflection[j]:j,rj=flip?family[half].reflection[i]:i;
                local+=Count(left[i*small+j])*right[ri*small+rj];
            }
        }else for(Mask choices=full^s;choices;choices&=choices-1) {
            Mask x=choices&-choices,t=full^(s|x);bool flip=mirror[t]<t;
            const auto& right=table[flip?mirror[t]:t];
            const auto& a=family[half].insert[std::popcount(s&(x-1))];
            const auto& b=family[half].insert[std::popcount(t&(x-1))];
            for(unsigned i=0;i<small;++i) {
                size_t ri=flip?family[half+1].reflection[a[i]]:a[i];
                for(unsigned j=0;j<small;++j) {
                    size_t rj=flip?family[half].reflection[j]:j;
                    local+=Count(left[i*big+b[j]])*right[rj*big+ri];
                }
            }
        }
        failures+=frequency*local;
    }
    return failures;
}
int main(int argc,char** argv) {
    if(argc!=3 && argc!=4)return 2;
    unsigned n=std::stoul(argv[1]),threads=std::stoul(argv[2]);
    bool audit=argc==4 && std::string(argv[3])=="--audit";
    if(n>20 || !threads || threads>32 || (argc==4 && !audit))return 2;
    Count fac=1;for(unsigned j=2;j<=n;++j)fac*=j;
    auto run=[&](bool raw) {return n/2<=8?calculate<std::uint16_t>(n,threads,raw):calculate<std::uint32_t>(n,threads,raw);};
    if(audit && fac!=run(true))throw std::logic_error("unrestricted count disagrees with n!");
    Count failed=run(false);
    if(failed>fac)throw std::logic_error("invalid count");
    std::cout<<n<<" "<<fac-failed<<" "<<fac<<" "<<failed<<"\n";
}
