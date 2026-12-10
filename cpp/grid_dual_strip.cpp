// Exact low-rank series of the dual open grid, including its exterior face.
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using State=std::vector<unsigned>;
struct Operator {
    std::vector<unsigned> fixed;
    std::vector<std::vector<unsigned>> sources;
};
State canonical(State z) {
    std::map<unsigned,unsigned> names;
    for(auto &v:z) {
        auto p=names.find(v);
        if(p==names.end()) p=names.emplace(v,unsigned(names.size())).first;
        v=p->second;
    }
    return z;
}
State target(State z,unsigned i,unsigned j,bool vertical) {
    if(vertical) z[i]=unsigned(z.size());
    else {
        unsigned a=z[i],b=z[j];
        for(auto &v:z) if(v==b)v=a;
    }
    return canonical(z);
}
struct Strip {
    unsigned w,K,bits,stride;
    mp_bitcnt_t cutoff;
    std::vector<State> states;
    std::map<State,unsigned> ids;
    std::vector<Operator> horizontal,vertical;
    std::vector<mpz_class> data;
    mpz_class tmp;
    std::map<State,std::vector<unsigned>> closure;
    Strip(unsigned width,unsigned degree,unsigned length):
        w(width),K(degree),bits(8*((2*w*length+w+length+8)/8)),stride(3*K+1),
        cutoff(mp_bitcnt_t(bits)*stride*(K+1)) {
        // The exterior marker stays at frontier position w. Side joins and
        // ordinary joins/detaches generate exactly the reachable states.
        State empty(w+1);
        for(unsigned i=0;i<=w;++i)empty[i]=i;
        std::vector<std::pair<unsigned,unsigned>> edges;
        for(unsigned i=0;i+1<w;++i)edges.push_back({i,i+1});
        edges.push_back({0,w});edges.push_back({w-1,w});
        states.push_back(empty);ids[empty]=0;
        for(unsigned s=0;s<states.size();++s) {
            auto add=[&](State z) {
                if(!ids.count(z)){ids[z]=unsigned(states.size());states.push_back(std::move(z));}
            };
            for(unsigned i=0;i<w;++i)add(target(states[s],i,i,true));
            for(auto [i,j]:edges)add(target(states[s],i,j,false));
        }
        for(unsigned i=0;i<w;++i)vertical.push_back(make(i,i,true));
        for(auto [i,j]:edges)horizontal.push_back(make(i,j,false));
        data.resize(states.size());
        // Each chosen top boundary edge attaches a fresh cell to the exterior.
        for(unsigned mask=0;mask<(1u<<w);++mask) {
            auto z=empty;
            for(unsigned i=0;i<w;++i)if(mask&(1u<<i))z[i]=w;
            unsigned d=__builtin_popcount(mask);
            if(d<=K)mpz_setbit(data[ids.at(canonical(z))].get_mpz_t(),mp_bitcnt_t(bits)*stride*d);
        }
        for(unsigned s=0;s<states.size();++s) {
            const auto &z=states[s];
            std::vector<unsigned> sizes(w+1);
            for(unsigned i=0;i<w;++i)++sizes[z[i]];
            State key{sizes[z[w]]};sizes[z[w]]=0;
            for(unsigned d:sizes)if(d)key.push_back(d);
            std::sort(key.begin()+1,key.end());closure[key].push_back(s);
        }
    }
    Operator make(unsigned i,unsigned j,bool v) const {
        Operator op;
        std::map<unsigned,std::vector<unsigned>> groups;
        for(unsigned s=0;s<states.size();++s) {
            unsigned dest=ids.at(target(states[s],i,j,v));
            auto &g=groups[dest];
            if(dest!=s)g.push_back(s);
        }
        for(const auto &[dest,src]:groups){op.fixed.push_back(dest);op.sources.push_back(src);}
        return op;
    }
    void shift(mpz_class &dst,const mpz_class &src,unsigned delta) {
        mpz_mul_2exp(dst.get_mpz_t(),src.get_mpz_t(),delta);
        mpz_fdiv_r_2exp(dst.get_mpz_t(),dst.get_mpz_t(),cutoff);
    }
    void apply(const Operator &op,bool v) {
        for(unsigned q=0;q<op.fixed.size();++q) {
            auto &dest=data[op.fixed[q]];
            if(v) {
                shift(tmp,dest,bits*stride);dest+=tmp;
                for(unsigned s:op.sources[q]) {
                    dest+=data[s];shift(data[s],data[s],bits*stride);
                }
            } else {
                shift(tmp,dest,bits);dest+=tmp;
                tmp=0;
                for(unsigned s:op.sources[q])tmp+=data[s];
                shift(tmp,tmp,bits*stride);dest+=tmp;
            }
            mpz_fdiv_r_2exp(dest.get_mpz_t(),dest.get_mpz_t(),cutoff);
        }
    }
    void persist(unsigned l,const std::filesystem::path &folder) const {
        mpz_class total=0;
        // Sum the bottom edges after grouping partitions by frontier block sizes.
        // The first edge from a new block has rank one, and the rest are cycles.
        mpz_class unit=1,cyc=unit<<bits,rank=unit<<(bits*stride);
        std::vector<mpz_class> power(w+1,1);
        for(unsigned i=1;i<=w;++i)power[i]=power[i-1]*(1+cyc);
        for(const auto &[key,idsInGroup]:closure) {
            mpz_class amount=0;
            for(auto s:idsInGroup)amount+=data[s];
            mpz_class factor=power[key[0]];
            for(unsigned i=1;i<key.size();++i)
                factor*=1+rank*((power[key[i]]-1)>>bits);
            total+=amount*factor;
        }
        mpz_fdiv_r_2exp(total.get_mpz_t(),total.get_mpz_t(),cutoff);
        std::string stem=std::to_string(w)+"-"+std::to_string(l)+"-"+std::to_string(K);
        auto path=folder/(stem+".hex"),pending=folder/(stem+".part");
        std::ofstream out(pending);
        out<<w<<" "<<l<<" "<<K<<" "<<bits<<" "<<stride<<"\n"<<total.get_str(16)<<"\n";
        out.close();if(!out)throw std::runtime_error("sample write failed");
        std::filesystem::rename(pending,path);
        std::cout<<"width "<<w<<" length "<<l<<" order "<<K<<" states "<<states.size()<<std::endl;
    }
};
int main(int argc,char **argv) {
    if(argc!=5) {std::cerr<<"usage: grid_dual_strip width maximum_length order output_directory\n";return 2;}
    unsigned w=std::stoul(argv[1]),l=std::stoul(argv[2]),k=std::stoul(argv[3]);
    if(w<1||w>12||l<1||l>100||k<1||k>100)throw std::invalid_argument("unsupported strip dimensions");
    std::filesystem::path folder=argv[4];std::filesystem::create_directories(folder);
    Strip strip(w,k,l);
    for(unsigned row=1;row<=l;++row) {
        if(std::filesystem::exists("quota-stop"))return 0;
        if(row>1)for(const auto &op:strip.vertical)strip.apply(op,true);
        for(const auto &op:strip.horizontal)strip.apply(op,false);
        strip.persist(row,folder);
    }
}
