// Exact even-size permutation counts with bounded-memory blocks at the central cut.
#include "lis_crossing_simd.hpp"
#include <map>
#include <set>

using Small=std::uint16_t;
using Tables=std::vector<std::vector<Small>>;
struct Problem {
    unsigned n,h,threads;
    Mask full,distinguished;
    std::vector<Family> family;
    std::vector<Mask> mirror;
    std::vector<Count> multiplicity;
    Problem(unsigned length,unsigned pairs,unsigned workers)
        : n(length),h(n/2),threads(workers),full((Mask(1)<<n)-1),distinguished(0),family(profile_families(n)),mirror(full+1) {
        Mask low=(Mask(1)<<pairs)-1;distinguished=low|(low<<(n-pairs));
        for(Mask s=0;s<=full;++s)mirror[s]=reflect_mask(s,n);
        multiplicity={1};
        for(unsigned k=0;k<h;++k) {
            std::vector<Count> next(family[k+1].values.size());
            for(const auto& ids:family[k].insert)for(size_t u=0;u<ids.size();++u)next[ids[u]]+=multiplicity[u];
            multiplicity.swap(next);
            if(*std::max_element(multiplicity.begin(),multiplicity.end())>65535)
                throw std::overflow_error("Use 32-bit half counters for this size");
        }
    }
    bool allowed(Mask s,Mask sig,unsigned k) const {
        return !(s&(distinguished^sig)) && unsigned(std::popcount(sig&~s))<=h-k;
    }
    Tables prefixes(Mask sig,bool raw) const {
        Tables tab(full+1);
        const bool normalized=mirror[sig]==sig;
        for(unsigned k=0;k<=h;++k) {
            const unsigned t=n-k;
            std::vector<Mask> jobs;std::vector<std::atomic<unsigned>> readers(full+1);
            for(Mask s=0;s<=full;++s) {
                if(unsigned(std::popcount(s))!=k || !allowed(s,sig,k) || (normalized && mirror[s]<s))continue;
                jobs.push_back(s);
                for(Mask rest=s;rest;rest&=rest-1) {
                    Mask pred=s^(rest&-rest);
                    ++readers[normalized?std::min(pred,mirror[pred]):pred];
                }
            }
            std::atomic<size_t> index{0};
            auto run=[&]() {
                for(;;) {
                    size_t idx=index.fetch_add(1);if(idx>=jobs.size())return;
                    Mask s=jobs[idx],avail=full^s;
                    const size_t nl=family[k].values.size(),nr=family[t].values.size();
                    auto& dst=tab[s];dst.assign(nl*nr,k?0:1);
                    for(Mask rest=s;rest;rest&=rest-1) {
                        Mask x=rest&-rest,pred=s^x;
                        const bool f=normalized && mirror[pred]<pred;
                        if(f)pred=mirror[pred];
                        const auto& src=tab[pred];
                        const auto& forward=family[k-1].insert[std::popcount(s&(x-1))];
                        const auto& back=family[t].insert[std::popcount(avail&(x-1))];
                        const size_t oldCols=family[t+1].values.size();
                        std::vector<unsigned> changed;
                        if(f) {changed.reserve(back.size());for(auto j:back)changed.push_back(family[t+1].reflection[j]);}
                        const auto& js=f?changed:back;
                        for(unsigned i=0;i<forward.size();++i) {
                            auto* a=src.data()+size_t(f?family[k-1].reflection[i]:i)*oldCols;
                            auto* b=dst.data()+size_t(forward[i])*nr;
                            for(size_t j=0;j<nr;++j)b[j]+=a[js[j]];
                        }
                        if(readers[pred].fetch_sub(1)==1)std::vector<Small>().swap(tab[pred]);
                    }
                    if(!raw) {
                        auto l=pack(family[k],s,n),r=pack(family[t],avail,n);
                        if(n<16)screen<Small,false>(dst,l,r);else screen<Small,true>(dst,l,r);
                    }
                }
            };
            std::vector<std::thread> pool;
            for(unsigned j=1;j<threads;++j)pool.emplace_back(run);
            run();for(auto& p:pool)p.join();
            if(std::filesystem::exists("quota-stop"))throw std::runtime_error("stopping point reached");
        }
        return tab;
    }
    Count dot(const Tables& a,const Tables& b,Mask sig,bool reflectRight) const {
        const size_t size=family[h].values.size();
        const auto& refl=family[h].reflection;
        const bool norm=mirror[sig]==sig;
        Count sum=0;
        for(Mask s=0;s<=full;++s) {
            if(unsigned(std::popcount(s))!=h || (s&distinguished)!=sig || (norm && mirror[s]<s))continue;
            Mask t=full^s;bool f=reflectRight;
            if(f)t=mirror[t];
            if(norm && mirror[t]<t){t=mirror[t];f=!f;}
            const auto& left=a[s];const auto& right=b[t];
            if(left.size()!=size*size || right.size()!=left.size())throw std::logic_error("missing central cut");
            Count local=0;
            // Tile both dimensions so that the transposed factor stays in cache.
            for(size_t k=0;k<size;k+=32)for(size_t j=0;j<size;++j) {
                const size_t jr=f?refl[j]:j;
                const auto* other=right.data()+jr*size;
                for(size_t i=k;i<std::min(k+32,size);++i)
                    local+=Count(left[i*size+j])*other[f?refl[i]:i];
            }
            sum+=(norm && mirror[s]!=s?2:1)*local;
        }
        return sum;
    }
    Count expected(Mask sig) const {
        // Count all permutations with this exact set of distinguished labels in the first half.
        unsigned chosen=std::popcount(sig),unknown=n-std::popcount(distinguished);
        if(chosen>h || unknown<h-chosen)return 0;
        Count c=1;for(unsigned i=1;i<=h-chosen;++i)c=c*(unknown-i+1)/i;
        Count f=1;for(unsigned i=2;i<=h;++i)f*=i;
        return c*f*f;
    }
    Count block(Mask sig,bool verify) const {
        Mask comp=distinguished^sig;
        bool single=comp==sig || comp==mirror[sig];
        auto calc=[&](bool raw) {
            auto a=prefixes(sig,raw);
            if(single)return dot(a,a,sig,comp!=sig);
            auto b=prefixes(comp,raw);
            return dot(a,b,sig,false);
        };
        if(verify && calc(true)!=expected(sig))throw std::logic_error("incorrect number of unrestricted paths");
        return calc(false);
    }
};
int main(int argc,char** argv) {
    if(argc!=5 && argc!=6)return 2;
    unsigned n=std::stoul(argv[1]),pairs=std::stoul(argv[2]),threads=std::stoul(argv[3]);
    bool audit=argc==6 && std::string(argv[5])=="--audit";
    if(!n || n>20 || n%2 || !pairs || 2*pairs>n || !threads || threads>32 || (argc==6 && !audit))return 2;
    std::filesystem::path dir=argv[4];std::filesystem::create_directories(dir);
    Problem prob(n,pairs,threads);std::set<Mask> signatures;
    for(Mask t=prob.distinguished;;t=(t-1)&prob.distinguished) {signatures.insert(t);if(!t)break;}
    Count total=0,all=0;
    for(Mask sig:signatures) {
        Mask c=prob.distinguished^sig;
        std::set<Mask> orbit{sig,c,prob.mirror[sig],prob.mirror[c]};
        if(sig!=*orbit.begin())continue;
        auto path=dir/(std::to_string(n)+"-"+std::to_string(pairs)+"-"+std::to_string(sig)+(audit?"-audited":"")+".txt");
        Count fail=0,unrestricted=prob.expected(sig);
        if(std::filesystem::exists(path)) {
            std::ifstream in(path);Mask key;unsigned m;Count ex;
            in>>key>>m>>fail>>ex;
            if(!in || key!=sig || m!=orbit.size() || ex!=unrestricted || fail>ex)throw std::runtime_error("invalid block file");
        } else {
            if(std::filesystem::exists("quota-stop"))return 3;
            fail=prob.block(sig,audit);
            if(fail>unrestricted)throw std::runtime_error("invalid block count");
            auto tmp=path.string()+".partial";std::ofstream out(tmp);
            out<<sig<<" "<<orbit.size()<<" "<<fail<<" "<<unrestricted<<"\n";out.close();
            if(!out)throw std::runtime_error("failed to save count");
            std::filesystem::rename(tmp,path);
        }
        std::cerr<<"signature "<<sig<<" orbit "<<orbit.size()<<" failures "<<fail<<" / "<<unrestricted<<"\n";
        total+=orbit.size()*fail;all+=orbit.size()*unrestricted;
    }
    Count fac=1;for(unsigned i=2;i<=n;++i)fac*=i;
    if(all!=fac || total>all)throw std::logic_error("incorrect total weight");
    std::cout<<n<<" "<<fac-total<<" "<<fac<<" "<<total<<"\n";
}
