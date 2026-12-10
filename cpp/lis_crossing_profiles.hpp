#pragma once
// Count permutations with disjoint longest increasing and decreasing subsequences.
// Every path in the two-sided patience-profile transfer is one permutation.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Mask = std::uint32_t;
using Count = std::uint64_t;
struct Profile { Mask low, high; };
struct Family {
    std::vector<Profile> values;
    std::vector<unsigned> reflection;
    // insert[rank][old] points to a profile of the next cardinality.
    std::vector<std::vector<unsigned>> insert;
};
static Mask with_gap(Mask m, unsigned rank) {
    const Mask cut=(Mask(1)<<rank)-1;
    return (m&cut)|((m&~cut)<<1);
}
static Profile append_at(Profile p,unsigned rank) {
    const Mask bit=Mask(1)<<rank;
    Mask low=with_gap(p.low,rank), high=with_gap(p.high,rank);
    const Mask bigger=low & -bit, smaller=high & (bit-1);
    return {(low^(bigger & -bigger))|bit,(high^std::bit_floor(smaller))|bit};
}
static Mask reflect_mask(Mask m,unsigned n) {
    Mask result=0;
    for(unsigned j=0;j<n;++j) {result=(result<<1)|(m&1);m>>=1;}
    return result;
}
static std::vector<Family> profile_families(unsigned n) {
    std::vector<Family> families(n+1);
    families[0].values.push_back({0,0}); families[0].reflection.push_back(0);
    for(unsigned k=0;k<n;++k) {
        auto& old=families[k]; auto& next=families[k+1];
        std::unordered_map<std::uint64_t,unsigned> ids;
        old.insert.resize(k+1);
        for(unsigned rank=0;rank<=k;++rank) {
            for(Profile u:old.values) {
                Profile v=append_at(u,rank);
                auto key=(std::uint64_t(v.high)<<32)|v.low;
                auto [it,fresh]=ids.emplace(key,unsigned(next.values.size()));
                if(fresh)next.values.push_back(v);
                old.insert[rank].push_back(it->second);
            }
        }
        for(Profile v:next.values) {
            auto key=(std::uint64_t(reflect_mask(v.low,k+1))<<32)|reflect_mask(v.high,k+1);
            next.reflection.push_back(ids.at(key));
        }
    }
    return families;
}
static Mask put_on(Mask ranks, Mask alphabet) {
    Mask ret=0;
    while(ranks) {
        Mask bit=alphabet & -alphabet;
        if(ranks&1)ret|=bit;
        ranks>>=1; alphabet^=bit;
    }
    return ret;
}
static std::vector<Profile> place(const Family& f,Mask alphabet) {
    std::vector<Profile> placed; placed.reserve(f.values.size());
    for(Profile p:f.values)placed.push_back({put_on(p.low,alphabet),put_on(p.high,alphabet)});
    return placed;
}
static bool has_cut(Profile left, Profile right) {
    // At value cut zero both low arms are empty. Passing a value updates its two possible arms.
    int inc=std::popcount(right.high), dec=std::popcount(left.high);
    int bestI=inc, bestD=dec, bestBoth=inc+dec;
    Mask changing=left.low|left.high|right.low|right.high;
    while(changing) {
        Mask x=changing & -changing;changing^=x;
        inc+=int(bool(left.low&x))-int(bool(right.high&x));
        dec+=int(bool(right.low&x))-int(bool(left.high&x));
        bestI=std::max(bestI,inc);bestD=std::max(bestD,dec);bestBoth=std::max(bestBoth,inc+dec);
    }
    return bestBoth==bestI+bestD;
}
