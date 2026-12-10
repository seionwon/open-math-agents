// Full rank-nullity polynomial mod 2 by reflecting an open square down its middle.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Key = std::uint64_t;
using Word = std::uint64_t;
constexpr int maxWidth = 12;

struct State {
    std::array<unsigned,maxWidth> label{};
    unsigned marks=0;
};

struct Basis {
    int width;
    explicit Basis(int w):width(w) {}
    Key pack(const State& state) const {
        std::array<int,16> fresh;
        fresh.fill(-1);
        Key result=0;
        unsigned marks=0,next=0;
        for(int i=0;i<width;++i) {
            unsigned old=state.label[i];
            if(fresh[old]<0) fresh[old]=next++;
            unsigned id=fresh[old];
            result|=Key(id)<<(4*i);
            if((state.marks>>old)&1u) marks|=1u<<id;
        }
        return result | (Key(marks)<<(4*width));
    }
    State unpack(Key key) const {
        State state;
        for(int i=0;i<width;++i) state.label[i]=(key>>(4*i))&15u;
        state.marks=key>>(4*width);
        return state;
    }
};

struct Ring {
    int vertices,cycles,words;
    explicit Ring(int n):vertices(n*n),cycles((n-1)*(n-1)),words(cycles/64+1) {}
    size_t size() const { return size_t(vertices+1)*words; }
};

struct Poly {
    std::vector<Word> coefficients;
    int lo,hi;
    explicit Poly(const Ring& ring):coefficients(ring.size()),lo(ring.vertices+1),hi(-1) {}
    void add(const Ring& ring,const Poly& source,int components,int cycles) {
        if(source.hi<source.lo) return;
        int high=source.hi+components;
        if(high>ring.vertices) throw std::runtime_error("component bound exceeded");
        const Word* src=source.coefficients.data()+size_t(source.lo)*ring.words;
        Word* dest=coefficients.data()+size_t(source.lo+components)*ring.words;
        if(cycles==0) {
            size_t count=size_t(source.hi-source.lo+1)*ring.words;
            for(size_t j=0;j<count;++j) dest[j]^=src[j];
        } else {
            for(int i=source.lo;i<=source.hi;++i) {
                Word carry=0;
                for(int j=0;j<ring.words;++j) {
                    Word v=*src++;
                    *dest++ ^= (v<<cycles)|carry;
                    carry=v>>(64-cycles);
                }
                if(carry) throw std::runtime_error("cycle bound exceeded");
            }
        }
        lo=std::min(lo,source.lo+components);
        hi=std::max(hi,high);
    }
};

using Table=std::unordered_map<Key,Poly>;
enum class Edge { vertical, centerVertical, horizontal, seam };

void advance(Table& table,const Ring& ring,const Basis& basis,Edge edge,int i) {
    Table next;
    next.reserve(table.size()*2);
    for(const auto& [key,value]:table) {
        auto add=[&](Key k,int extra,int cycle) {
            next.try_emplace(k,ring).first->second.add(ring,value,extra,cycle);
        };
        add(key,0,0);
        State state=basis.unpack(key);
        unsigned a=state.label[i];
        int extra=0,cycle=0;
        if(edge==Edge::vertical || edge==Edge::centerVertical) {
            // The identity branch took both vertical edges; omit them here.
            int count=std::count(state.label.begin(),state.label.begin()+basis.width,a);
            if(count==1) extra=((state.marks>>a)&1u)?1:2;
            state.label[i]=15; // give the fresh frontier vertex its own label
            if(edge==Edge::centerVertical)state.marks|=1u<<15;
        } else if(edge==Edge::horizontal) {
            unsigned b=state.label[i+1];
            if(a==b) cycle=2;
            else {
                bool ma=(state.marks>>a)&1u,mb=(state.marks>>b)&1u;
                cycle=ma&&mb;
                for(int j=0;j<basis.width;++j) if(state.label[j]==b)state.label[j]=a;
                if(mb)state.marks|=1u<<a;
            }
        } else {
            cycle=(state.marks>>a)&1u;
            state.marks|=1u<<a;
        }
        add(basis.pack(state),extra,cycle);
    }
    table.swap(next);
}

int main(int argc,char** argv) {
    if(argc!=3) {std::cerr<<"usage: grid_mirror_parity side rank-table.csv\n";return 2;}
    int n=std::stoi(argv[1]),w=(n+1)/2;
    if(n<2 || w>maxWidth) return 2;
    Ring ring(n);
    Basis basis(w);
    State initial;
    for(int i=0;i<w;++i)initial.label[i]=i;
    if(n%2)initial.marks|=1u<<(w-1);
    Table table;
    Poly start(ring);start.lo=start.hi=0;start.coefficients[0]=1;
    table.emplace(basis.pack(initial),std::move(start));
    for(int row=0;row<n;++row) {
        if(row)for(int j=0;j<w;++j)
            advance(table,ring,basis,(n%2 && j==w-1)?Edge::centerVertical:Edge::vertical,j);
        for(int j=0;j<w-1;++j)advance(table,ring,basis,Edge::horizontal,j);
        if(n%2==0)advance(table,ring,basis,Edge::seam,w-1);
        std::cerr<<"side "<<n<<" row "<<row+1<<" frontier states "<<table.size()<<"\n";
        if(std::ifstream("quota-stop"))return 3;
    }
    Poly end(ring);
    for(const auto& [k,p]:table) {
        State a=basis.unpack(k);
        unsigned bits=0;
        for(int j=0;j<w;++j)bits|=1u<<a.label[j];
        int terminal=2*std::popcount(bits)-std::popcount(bits&a.marks);
        end.add(ring,p,terminal-1,0);
    }
    std::ofstream out(argv[2]);
    out<<"components_minus_one,cycle_rank,edge_subsets_mod_2\n";
    for(int i=0;i<ring.vertices;++i)for(int j=0;j<=ring.cycles;++j)
        if((end.coefficients[size_t(i)*ring.words+j/64]>>(j%64))&1u)out<<i<<","<<j<<",1\n";
    return out?0:4;
}
