// Disjoint LIS and LDS by a horizontal/vertical cut and four patience tableaux.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

struct Event { int lower,upper; };
struct Trace {
    std::vector<Event> small,large;
    int increasing,decreasing;
};
static Trace trace(const std::vector<int>& p,bool reverse) {
    const int n=p.size();
    Trace t{std::vector<Event>(n),std::vector<Event>(n),0,0};
    std::vector<int> a,b;
    for(int step=0;step<n;++step) {
        const int i=reverse?n-1-step:step, x=p[i], z=n+1-x;
        auto increment=[&](int v,std::vector<int>& vtail) {
            auto it=std::lower_bound(vtail.begin(),vtail.end(),v);
            if(it==vtail.end()) {vtail.push_back(v);return n+1;}
            const int old=*it;*it=v;return old;
        };
        t.small[i]={x,increment(x,a)};
        t.large[i]={n+1-increment(z,b),x};
    }
    t.increasing=a.size();t.decreasing=b.size();
    return t;
}
class RangeMax {
    int size=1;
    std::vector<int> tree,lazy;
    void add(int node,int l,int r,int a,int b,int delta) {
        if(b<=l || r<=a)return;
        if(a<=l && r<=b) {tree[node]+=delta;lazy[node]+=delta;return;}
        const int mid=(l+r)/2;
        add(2*node,l,mid,a,b,delta);
        add(2*node+1,mid,r,a,b,delta);
        tree[node]=lazy[node]+std::max(tree[2*node],tree[2*node+1]);
    }
public:
    explicit RangeMax(const std::vector<int>& v) {
        while(size<int(v.size()))size*=2;
        tree.assign(2*size,-1000000000);lazy.assign(2*size,0);
        std::copy(v.begin(),v.end(),tree.begin()+size);
        for(int i=size-1;i>0;--i)tree[i]=std::max(tree[2*i],tree[2*i+1]);
    }
    void change(int a,int b,int val) {if(a<b)add(1,0,size,a,b,val);}
    void endpoints(int a,int b,int val) {
        if(a<b)change(a,b,val);else if(b<a)change(b,a,-val);
    }
    int maximum() const{return tree[1];}
};
static bool crossing(const std::vector<int>& p) {
    int n=p.size();
    auto f=trace(p,false),b=trace(p,true);
    const int target=f.increasing+f.decreasing;
    std::vector<int> dif(n+2);
    for(int i=0;i<n;++i)for(Event e:{b.small[i],b.large[i]}) {++dif[e.lower];--dif[e.upper];}
    for(int i=1;i<=n;++i)dif[i]+=dif[i-1];
    dif.pop_back();
    RangeMax seg(dif);
    if(seg.maximum()==target)return true;
    for(int i=0;i<n;++i) {
        // Both small-threshold changes start at x; both large ones end there.
        seg.endpoints(b.small[i].upper,f.small[i].upper,1);
        seg.endpoints(f.large[i].lower,b.large[i].lower,1);
        if(seg.maximum()==target)return true;
    }
    return false;
}
static bool brute(const std::vector<int>& p) {
    const int n=p.size(),count=1<<n;
    std::vector<int>a(count),b(count);
    int L=0,D=0;
    for(int mask=0;mask<count;++mask) {
        bool inc=true,dec=true;int last=-1,length=0;
        for(int j=0;j<n;++j)if((mask>>j)&1) {
            if(length) {inc &= last<p[j];dec &= last>p[j];}
            last=p[j];++length;
        }
        a[mask]=inc?length:0;b[mask]=dec?length:0;
        L=std::max(L,a[mask]);D=std::max(D,b[mask]);
    }
    for(int bit=1;bit<count;bit*=2)for(int mask=0;mask<count;++mask)if(mask&bit)b[mask]=std::max(b[mask],b[mask^bit]);
    for(int mask=0;mask<count;++mask)if(a[mask]==L && b[(count-1)^mask]==D)return true;
    return false;
}
static std::uint64_t bounded(std::mt19937_64& g,std::uint64_t m) {
    const auto lo=(std::uint64_t(0)-m)%m;
    for(;;){auto x=g();if(x>=lo)return x%m;}
}
int main(int argc,char** argv) {
    if(argc<3)return 2;
    const std::string mode=argv[1];const int n=std::stoi(argv[2]);
    if(n<0 || n>10000000)return 2;
    std::vector<int> p(n);std::iota(p.begin(),p.end(),1);
    std::uint64_t hits=0,total=0;
    if(mode=="check" || mode=="exact") {
        if((mode=="check" && n>9)||n>13)return 2;
        do {const bool ok=crossing(p);if(mode=="check" && ok!=brute(p))throw std::logic_error("chain enumeration disagrees");
            hits+=ok;++total;
        }while(std::next_permutation(p.begin(),p.end()));
    }else if(mode=="sample" && argc==5) {
        const auto trials=std::stoull(argv[3]);std::mt19937_64 rng(std::stoull(argv[4]));
        while(total<trials) {
            for(int j=n;j>1;--j)std::swap(p[j-1],p[bounded(rng,j)]);
            hits+=crossing(p);++total;
        }
    }else return 2;
    std::cout<<mode<<" "<<n<<" "<<hits<<" "<<total<<"\n";
}
