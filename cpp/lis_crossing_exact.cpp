// Exact enumeration of disjoint longest ascending/descending subsequences, n<=16.
// A boundary signature is counted once per orbit of the eight square symmetries.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <string>
#include <iostream>
#include <numeric>
#include <set>
#include <thread>
#include <vector>
#if defined(__aarch64__)
#include <arm_neon.h>
#endif

using U=std::uint32_t;
using Vec=unsigned char __attribute__((vector_size(16)));
using Sig=std::array<int,4>;
struct Job {Sig s;int multiplicity;};
struct Result {std::uint64_t hits=0,total=0;};
static std::vector<Vec> small,large;
static std::atomic<bool> stop_work{false};
static int n;

static bool reached(Vec a,int target) {
#if defined(__aarch64__)
    return vmaxvq_u8(a)==target;
#else
    for(int i=0;i<16;++i)if(a[i]==target)return true;
    return false;
#endif
}
static std::set<Sig> orbit(Sig s) {
    std::set<Sig> seen;
    std::vector<Sig> stack{s};
    while(!stack.empty()) {
        auto [a,b,u,v]=stack.back();stack.pop_back();
        if(!seen.emplace(Sig{a,b,u,v}).second)continue;
        stack.push_back({b,a,n-1-u,n-1-v});
        stack.push_back({n-1-a,n-1-b,v,u});
        stack.push_back({u,v,a,b});
    }
    return seen;
}
static void append(U& lo,U& hi,U bit) {
    const U greater=lo&(-bit);
    lo=(lo^(greater&(-greater)))|bit;
    const U less=hi&((bit<<1)-1);
    hi=(hi^std::bit_floor(less))|bit;
}
struct Enumerator {
    std::array<int,17> fixed,perm,allLow;
    std::array<Vec,17> prefix;
    Result result;
    bool check(int longest) const {
        U lo=0,hi=0;
        for(int k=n;k>=0;--k) {
            if(reached(prefix[k]+small[lo]+large[hi],longest))return true;
            if(n==16 && allLow[k]+std::popcount(lo)==longest)return true;
            if(k)append(lo,hi,U(1)<<perm[k-1]);
        }
        return false;
    }
    void rec(int k,U free,U lo,U hi) {
        prefix[k]=small[lo]+large[hi];
        allLow[k]=std::popcount(lo);
        if(k==n) {
            ++result.total;
            result.hits+=check(std::popcount(lo)+std::popcount(hi));
            return;
        }
        U choices=fixed[k]<0?free:(U(1)<<fixed[k]);
        while(choices) {
            U bit=choices&(-choices);choices^=bit;perm[k]=std::countr_zero(bit);
            U a=lo,b=hi;append(a,b,bit);
            rec(k+1,free&~bit,a,b);
        }
    }
    Result run(Sig s) {
        fixed.fill(-1);
        fixed[0]=s[0];fixed[n-1]=s[1];fixed[s[2]]=0;fixed[s[3]]=n-1;
        U free=(U(1)<<n)-1;
        for(int k=0;k<n;++k)if(fixed[k]>=0)free&=~(U(1)<<fixed[k]);
        rec(0,free,0,0);return result;
    }
};
int main(int argc,char**argv) {
    if(argc!=3 && argc!=4)return 2;
    n=std::stoi(argv[1]);int threads=std::stoi(argv[2]);
    if(n<2 || n>16 || threads<1 || threads>20)return 2;
    const U N=U(1)<<n;small.resize(N);large.resize(N);
    for(U mask=0;mask<N;++mask)for(int c=0;c<16;++c) {
        small[mask][c]=std::popcount(mask&((U(1)<<c)-1));
        large[mask][c]=std::popcount(mask)-small[mask][c];
    }
    std::vector<Job> jobs;
    for(int a=0;a<n;++a)for(int b=0;b<n;++b)if(a!=b)
    for(int u=0;u<n;++u)for(int v=0;v<n;++v)if(u!=v) {
        if((a==0)!=(u==0) || (b==0)!=(u==n-1) || (a==n-1)!=(v==0) || (b==n-1)!=(v==n-1))continue;
        Sig s{a,b,u,v};auto o=orbit(s);
        if(s==*o.begin())jobs.push_back({s,int(o.size())});
    }
    std::vector<Result> answers(jobs.size());
    const std::filesystem::path checkpoint=argc==4?argv[3]:"";
    if(!checkpoint.empty())std::filesystem::create_directories(checkpoint);
    std::atomic<size_t> index{0};
    auto work=[&]() {
        for(;;) {
            auto i=index.fetch_add(1);
            if(i>=jobs.size() || stop_work.load())break;
            if((i%32==0)&&std::filesystem::exists("quota-stop")){stop_work.store(true);break;}
            auto path=checkpoint/(std::to_string(n)+"-"+std::to_string(i)+".txt");
            if(!checkpoint.empty() && std::filesystem::exists(path)) {
                std::ifstream in(path);Sig s;int mult;
                in>>s[0]>>s[1]>>s[2]>>s[3]>>mult>>answers[i].hits>>answers[i].total;
                if(!in || s!=jobs[i].s || mult!=jobs[i].multiplicity || answers[i].hits>answers[i].total)throw std::runtime_error("bad signature checkpoint");
            }else{
                Enumerator E;answers[i]=E.run(jobs[i].s);
                if(!checkpoint.empty()){
                    auto tmp=path.string()+".partial";std::ofstream out(tmp);
                    for(auto x:jobs[i].s)out<<x<<" ";
                    out<<jobs[i].multiplicity<<" "<<answers[i].hits<<" "<<answers[i].total<<"\n";out.close();
                    if(!out)throw std::runtime_error("could not write signature");
                    std::filesystem::rename(tmp,path);
                }
            }
        }
    };
    std::vector<std::thread> workers;
    for(int t=1;t<threads;++t)workers.emplace_back(work);
    work();for(auto& t:workers)t.join();
    if(stop_work.load())return 3;
    Result out;
    for(size_t i=0;i<jobs.size();++i) {
        out.total+=answers[i].total*jobs[i].multiplicity;
        out.hits+=answers[i].hits*jobs[i].multiplicity;
    }
    std::uint64_t fac=1;for(int i=2;i<=n;++i)fac*=i;
    if(out.total!=fac)return 1;
    std::cout<<n<<" "<<out.hits<<" "<<out.total<<" "<<jobs.size()<<"\n";
}
