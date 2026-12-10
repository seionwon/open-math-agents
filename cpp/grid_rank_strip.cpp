// Exact low-rank generating series for rectangular open grids, using GMP.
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
State target(State z,unsigned i,bool vertical) {
    if(vertical) z[i]=unsigned(z.size());
    else {
        unsigned a=z[i],b=z[i+1];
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
    Strip(unsigned width,unsigned degree,unsigned length):
        w(width),K(degree),bits(8*((w*(length-1)+(w-1)*length+8)/8)),stride(K+1),
        cutoff(mp_bitcnt_t(bits)*stride*(K+1)) {
        State empty(w);
        for(unsigned i=0;i<w;++i)empty[i]=i;
        states.push_back(empty);ids[empty]=0;
        for(unsigned s=0;s<states.size();++s) {
            for(unsigned i=0;i<2*w-1;++i) {
                auto z=target(states[s],i<w?i:i-w,i<w);
                if(!ids.count(z)) {ids[z]=states.size();states.push_back(z);}
            }
        }
        for(unsigned i=0;i<w;++i)vertical.push_back(make(i,true));
        for(unsigned i=0;i+1<w;++i)horizontal.push_back(make(i,false));
        data.resize(states.size());data[0]=1;
    }
    Operator make(unsigned i,bool v) const {
        Operator op;
        std::map<unsigned,std::vector<unsigned>> groups;
        for(unsigned s=0;s<states.size();++s) {
            unsigned dest=ids.at(target(states[s],i,v));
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
        for(const auto &v:data)total+=v;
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
    if(argc!=5) {std::cerr<<"usage: grid_rank_strip width maximum_length order output_directory\n";return 2;}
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
