/*
 * Fixed-point, signed, open-grid Tutte transfer. Noncrossing partitions of w
 * sites are noncrossing matchings of 2w points. Adjacent join and detach are
 * the same local reconnection, at alternating positions around the boundary.
 * Requires C++20, GMP and 64-bit limbs.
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

using Word=std::uint32_t;
using Id=std::uint32_t;
using Limb=mp_limb_t;
static_assert(sizeof(Limb)==8 && GMP_NAIL_BITS==0);

struct Basis {
    int n;
    Word mask;
    std::vector<Word> words;
    std::vector<std::uint64_t> membership;
    std::vector<Id> prefix,back,back2,offset,parents;
    Basis(int width): n(width),mask(width==16 ? ~Word(0) : (Word(1)<<(2*width))-1) {
        list(0,0,0);
        membership.resize((std::uint64_t(mask)+64)/64);
        for (Word w:words) membership[w>>6]|=UINT64_C(1)<<(w&63);
        prefix.resize(membership.size());
        Id running=0;
        for (size_t i=0;i<prefix.size();i++) {
            prefix[i]=running; running+=std::popcount(membership[i]);
        }
        assert(running==words.size());
        back.resize(words.size());
        for (Id i=0;i<words.size();i++) {
            Word w=words[i];
            int k=close(w,0);
            Word rot=((w<<1)&mask)|bit(k-1);
            back[id(rot)]=i;
        }
        back2.resize(words.size());
        for(Id i=0;i<words.size();i++) back2[i]=back[back[i]];
        // With lexicographically increasing Dyck words all fixed states
        // (the first pair closes immediately) occupy one initial interval.
        for (Word w:words) {
            if (w&bit(1)) break;
            offset.push_back(parents.size());
            for (int a=2; a<2*n;) {
                int b=close(w,a);
                parents.push_back(id((w|bit(1))&~bit(a)));
                a=b+1;
            }
        }
        offset.push_back(parents.size());
        assert(parents.size()+offset.size()-1==words.size());
        std::vector<std::uint64_t>().swap(membership);
        std::vector<Id>().swap(prefix);
    }
    Word bit(int pos) const {return Word(1)<<(2*n-pos-1);}
    void list(int open,int closed,Word w) {
        if (closed==n) {words.push_back(w);return;}
        if (closed<open) list(open,closed+1,w<<1);
        if (open<n) list(open+1,closed,(w<<1)|1);
    }
    int close(Word w,int a) const {
        int bal=0;
        for (int k=a;k<2*n;k++) {
            bal+=(w&bit(k))?1:-1;
            if (!bal) return k;
        }
        std::abort();
    }
    Id id(Word w) const {
        auto bitmask=UINT64_C(1)<<(w&63);
        assert(membership[w>>6]&bitmask);
        return prefix[w>>6]+std::popcount(membership[w>>6]&(bitmask-1));
    }
};

// modulus is a power of two. Newton differences eliminate every point
// with 2(i+j)+v2(i!)+v2(j!) at or above the requested precision.
template<class T,size_t lanes>
void residue_table(int width,int precision,int threads) {
    using Vec=std::array<T,lanes>;
    Basis b(width);
    size_t N=b.words.size();
    std::vector<std::pair<int,int>> nodes;
    auto valuation=[](unsigned i){return 3*i-std::popcount(i);};
    for(unsigned i=0;valuation(i)<static_cast<unsigned>(precision);i++)
        for(unsigned j=0;valuation(i)+valuation(j)<static_cast<unsigned>(precision);j++)
            nodes.emplace_back(int(i),int(j));
    std::uint32_t modmask=precision==32?UINT32_MAX:((UINT32_C(1)<<precision)-1);
    for(size_t off=0;off<nodes.size();off+=lanes) {
        size_t live=std::min(lanes,nodes.size()-off);Vec x{},y{};
        for(size_t k=0;k<live;k++) {
            x[k]=static_cast<T>(4*nodes[off+k].first-1);
            y[k]=static_cast<T>(4*nodes[off+k].second-1);
        }
        std::vector<Vec> a(N),c(N);
        a[0].fill(1);
        auto transform=[&](const std::vector<Id>& inv,const Vec* factor) {
            auto run=[&](size_t first,size_t last) {
                for(size_t d=first;d<last;d++) {
                    Id s=inv[d];Vec v=a[s];
                    if(factor && s+1<b.offset.size()) {
                        for(size_t k=0;k<lanes;k++) v[k]=static_cast<T>(std::uint32_t(v[k])*(*factor)[k]);
                        for(Id j=b.offset[s];j<b.offset[s+1];j++) {
                            auto const& source=a[b.parents[j]];
                            for(size_t k=0;k<lanes;k++) v[k]=static_cast<T>(v[k]+source[k]);
                        }
                    }
                    c[d]=v;
                }
            };
            std::vector<std::thread> pool;
            for(int t=1;t<threads;t++) pool.emplace_back(run,N*t/threads,N*(t+1)/threads);
            run(0,N/threads);
            for(auto& worker:pool)worker.join();
            a.swap(c);
        };
        for(int row=0;row<width;row++) {
            if(row)for(int j=0;j<width;j++)transform(b.back2,&x);
            if(width>1) {
                transform(b.back,nullptr);
                for(int j=1;j<width;j++)transform(b.back2,&y);
                transform(b.back,nullptr);
            }
        }
        std::vector<Vec> by_blocks(width+1);Vec total{};
        for(size_t i=0;i<N;i++) {
            auto& z=by_blocks[std::popcount(b.words[i]&UINT32_C(0xaaaaaaaa))];
            for(size_t k=0;k<lanes;k++)z[k]=static_cast<T>(z[k]+a[i][k]);
        }
        for(int i=width;i>0;i--)for(size_t k=0;k<lanes;k++)
            total[k]=static_cast<T>(std::uint32_t(total[k])*(std::uint32_t(x[k])-1)+by_blocks[i][k]);
        for(size_t k=0;k<live;k++)std::cout<<width<<","<<nodes[off+k].first<<","<<nodes[off+k].second<<","<<(total[k]&modmask)<<"\n";
        std::cout.flush();
        std::cerr<<"side "<<width<<" Newton nodes "<<off+live<<"/"<<nodes.size()<<"\n";
    }
}

// Multiply by a signed, arbitrarily large integer modulo the working limb count.
// Low-limb truncation is exact in the quotient ring. Small factors keep a single GMP call.
struct PointFactor {
    std::vector<Limb> magnitude;
    bool negative;
    explicit PointFactor(const mpz_class& z) : magnitude(std::max<size_t>(1,mpz_size(z.get_mpz_t()))),negative(z<0) {
        size_t count;
        mpz_export(magnitude.data(),&count,-1,sizeof(Limb),0,0,z.get_mpz_t());
    }
    void multiply(Limb* dest,const Limb* src,mp_size_t n) const {
        mpn_mul_1(dest,src,n,magnitude.front());
        for (size_t k=1;k<magnitude.size() && k<size_t(n);k++)
            if (magnitude[k]) mpn_addmul_1(dest+k,src,n-k,magnitude[k]);
        if (negative) mpn_neg(dest,dest,n);
    }
};

int main(int argc,char** argv) {
    if(argc==5 && std::string(argv[1])=="--residues") {
        int width=std::stoi(argv[2]),precision=std::stoi(argv[3]),threads=std::stoi(argv[4]);
        if(width<1 || width>16 || precision<1 || precision>32 || threads<1 || threads>32) return 2;
        if(precision<=16)residue_table<std::uint16_t,16>(width,precision,threads);
        else residue_table<std::uint32_t,8>(width,precision,threads);
        return 0;
    }
    if (argc!=6) {std::cerr<<"usage: grid_points width height x y threads\n";return 2;}
    int w=std::stoi(argv[1]),h=std::stoi(argv[2]),nt=std::stoi(argv[5]);
    mpz_class x,y;
    if (mpz_set_str(x.get_mpz_t(),argv[3],10) || mpz_set_str(y.get_mpz_t(),argv[4],10)) return 2;
    if (w<1 || w>16 || h<1 || h>64 || nt<1 || nt>32) return 2;
    Basis b(w);
    const int nodes=w*h,edges=2*w*h-w-h;
    mpz_class bound=std::max({mpz_class(1),mpz_class(abs(x-1)),mpz_class(abs(y-1))});
    mpz_class top=bound-1;
    size_t factor_bits=top==0 ? 0 : mpz_sizeinbase(top.get_mpz_t(),2);
    // Each grid edge set is the union of two forests, so |A|<=2 rank(A).
    // Thus closed components plus nullity never exceed the number of sites.
    if (factor_bits>(std::numeric_limits<size_t>::max()-edges-65)/nodes) return 2;
    size_t bits=edges+nodes*factor_bits+2;
    size_t limbs=(bits+63)/64;
    if (limbs>std::vector<Limb>().max_size()/b.words.size() ||
        limbs>size_t(std::numeric_limits<mp_size_t>::max())) return 2;
    const PointFactor xfactor(x),yfactor(y);
    const size_t size=b.words.size();
    std::vector<Limb> a(size*limbs),c(size*limbs);
    // The all-singleton partition is the lexicographically smallest word.
    a[0]=1;
    auto transform=[&](const std::vector<Id>& inv,const PointFactor* factor) {
        auto chunk=[&](size_t first,size_t last) {
            for (size_t i=first;i<last;i++) {
                Id s=inv[i];auto dst=&c[i*limbs];auto src=&a[size_t(s)*limbs];
                if (factor && s+1<b.offset.size()) {
                    factor->multiply(dst,src,limbs);
                    for (Id j=b.offset[s];j<b.offset[s+1];j++)
                        mpn_add_n(dst,dst,&a[size_t(b.parents[j])*limbs],limbs);
                } else std::copy_n(src,limbs,dst);
            }
        };
        std::vector<std::thread> workers;
        for (int t=1;t<nt;t++) workers.emplace_back(chunk,size*t/nt,size*(t+1)/nt);
        chunk(0,size/nt);
        for(auto& t:workers)t.join();
        a.swap(c);
    };
    for (int i=0;i<h;i++) {
        if (i) for (int j=0;j<w;j++) transform(b.back2,&xfactor);
        if (w>1) {
            transform(b.back,nullptr);
            for(int j=1;j<w;j++) transform(b.back2,&yfactor);
            transform(b.back,nullptr);
        }
        std::cerr<<w<<"x"<<h<<" point "<<x<<","<<y<<" row "<<i+1<<"/"<<h<<"\n";
    }
    std::vector<Limb> bins((w+1)*limbs);
    for(size_t i=0;i<size;i++) {
        unsigned blocks=std::popcount(b.words[i]&UINT32_C(0xaaaaaaaa));
        auto dst=&bins[size_t(blocks)*limbs];
        mpn_add_n(dst,dst,&a[i*limbs],limbs);
    }
    mpz_class total=0, coefficient,mod=mpz_class(1)<<(64*limbs);
    for (int i=w;i>=1;i--) {
        mpz_import(coefficient.get_mpz_t(),limbs,-1,sizeof(Limb),0,0,&bins[i*limbs]);
        total=total*(x-1)+coefficient;
    }
    mpz_mod(total.get_mpz_t(),total.get_mpz_t(),mod.get_mpz_t());
    if (total>mod/2) total-=mod;
    std::cout<<w<<","<<h<<","<<x<<","<<y<<","<<total<<"\n";
}
