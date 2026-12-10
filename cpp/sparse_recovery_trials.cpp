// Simulate the first recovery of a fixed coordinate in a uniform binary Hamming ball.
// Compile with clang++ or g++ -O3 -std=c++20. Arguments are n, k, trials, seed.
#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <vector>

using Wide=__uint128_t;
using Word=std::uint64_t;

struct Ball {
    int n, k;
    std::vector<Wide> counts;
    Wide total,mask;
    bool needHigh;
    Ball(int dimension,int radius):n(dimension),k(radius),counts(k+1),total(1),mask(0),needHigh(false){
        Wide choose=1;
        counts[0]=1;
        for(int i=1;i<=k;++i){
            const unsigned factor=n-i+1;
            if(choose>~Wide(0)/factor) throw std::overflow_error("binomial numerator exceeds 128 bits");
            choose=choose*factor/i;
            if(~Wide(0)-total<choose) throw std::overflow_error("ball size exceeds 128 bits");
            total+=choose;
            counts[i]=total;
        }
        for(Wide x=total-1;x!=0;x>>=1)mask=(mask<<1)|1;
        needHigh=mask>std::numeric_limits<Word>::max();
    }
    int drawWeight(std::mt19937_64& rng)const{
        Wide v;
        do{
            v=rng();
            if(needHigh)v|=Wide(rng())<<64;
            v&=mask;
        }while(v>=total);
        return std::upper_bound(counts.begin(),counts.end(),v)-counts.begin();
    }
};

struct Elimination {
    int n,columns;
    std::vector<Word> pivots,row;
    std::vector<bool> occupied;
    Elimination(int dim):n(dim),columns((dim+63)/64),pivots(n*columns),row(columns),occupied(n){}
    std::uint64_t run(const Ball& ball,std::mt19937_64& rng){
        std::fill(occupied.begin(),occupied.end(),false);
        std::uniform_int_distribution<int> coordinate(0,n-1);
        for(std::uint64_t step=1;;++step){
            std::fill(row.begin(),row.end(),0);
            const int weight=ball.drawWeight(rng);
            int hi=-1;
            for(int picked=0;picked<weight;){
                const int j=coordinate(rng), word=j/64;
                const Word bit=Word(1)<<(j%64);
                if(row[word]&bit)continue;
                row[word]|=bit;hi=std::max(hi,word);++picked;
            }
            for(;hi>=0;){
                if(!row[hi]){--hi;continue;}
                const int p=64*hi+63-std::countl_zero(row[hi]);
                // With largest-pivot elimination a pivot at coordinate zero is e_0 itself.
                if(p==0)return step;
                Word* basis=pivots.data()+size_t(p)*columns;
                if(!occupied[p]){
                    std::copy_n(row.data(),hi+1,basis);occupied[p]=true;break;
                }
                for(int j=0;j<=hi;++j)row[j]^=basis[j];
            }
        }
    }
};

int main(int argc,char** argv){
    if(argc!=5){std::cerr<<"supply n, k, number of trials and seed\n";return 2;}
    const int n=std::stoi(argv[1]),k=std::stoi(argv[2]),trials=std::stoi(argv[3]);
    if(n<1||n>4096||k<1||k>n||trials<2)return 2;
    const Word seed=std::stoull(argv[4]);
    std::mt19937_64 rng(seed);
    Ball ball(n,k);Elimination elimination(n);
    long double sum=0,sum2=0;
    int at90=0,at93=0,at100=0;
    for(int i=0;i<trials;++i){
        Word t=elimination.run(ball,rng);
        sum+=t;sum2+=static_cast<long double>(t)*t;
        at90+=100*t<=90ULL*n;at93+=100*t<=93ULL*n;at100+=t<=unsigned(n);
    }
    long double mean=sum/trials;
    long double stderr=std::sqrt(std::max(0.0L,(sum2-sum*mean)/(trials-1)/trials));
    std::cout.precision(12);
    std::cout<<n<<','<<k<<','<<trials<<','<<seed<<','<<mean<<','<<stderr<<','<<mean/n<<','
             <<at90<<','<<at93<<','<<at100<<'\n';
}
