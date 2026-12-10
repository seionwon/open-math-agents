// Full two-sided profile transfer with optional unrestricted path audit.
#include "lis_crossing_profiles.hpp"

static Count enumerate(unsigned n,bool screen) {
    // Counts are exact for n<=20. The exponential state space limits practical runs first.
    const Mask full=(Mask(1)<<n)-1;
    auto fam=profile_families(n);
    std::vector<std::vector<Count>> table(full+1);
    table[0].assign(fam[n].values.size(),1);
    for(unsigned k=0;k<=n;++k) {
        const unsigned t=n-k;
        for(Mask used=0;used<=full;++used) {
            if(unsigned(std::popcount(used))!=k)continue;
            Mask unused=full^used;
            auto& src=table[used];
            auto left=place(fam[k],used), right=place(fam[t],unused);
            if(screen)for(unsigned i=0;i<left.size();++i)
                for(unsigned j=0;j<right.size();++j)
                    if(src[i*right.size()+j] && has_cut(left[i],right[j]))
                        src[i*right.size()+j]=0;
            if(k==n)return std::accumulate(src.begin(),src.end(),Count(0));
            const size_t nr=fam[t-1].values.size(), nl=fam[k+1].values.size();
            for(Mask rest=unused;rest;rest&=rest-1) {
                Mask x=rest & -rest;
                auto& dst=table[used|x];if(dst.empty())dst.assign(nl*nr,0);
                const auto& forward=fam[k].insert[std::popcount(used&(x-1))];
                const auto& backward=fam[t-1].insert[std::popcount(unused&(x-1))];
                for(unsigned i=0;i<left.size();++i) {
                    const Count* old=src.data()+i*right.size();
                    Count* next=dst.data()+size_t(forward[i])*nr;
                    for(unsigned j=0;j<nr;++j)next[j]+=old[backward[j]];
                }
            }
            std::vector<Count>().swap(src);
        }
    }
    throw std::logic_error("missing final profile");
}
int main(int argc,char** argv) {
    if(argc<2 || argc>3)return 2;
    int n=std::stoi(argv[1]);
    bool audit=argc==3 && std::string(argv[2])=="--audit";
    if(n<0 || n>20 || (argc==3 && !audit))return 2;
    Count fac=1;for(int j=2;j<=n;++j)fac*=j;
    if(audit && enumerate(n,false)!=fac)throw std::logic_error("unrestricted count disagrees with n!");
    Count bad=enumerate(n,true);
    if(bad>fac)throw std::logic_error("invalid count");
    std::cout<<n<<" "<<fac-bad<<" "<<fac<<" "<<bad<<"\n";
}
