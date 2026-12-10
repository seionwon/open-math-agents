#pragma once
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <vector>

// Noncrossing frontier states and the disjoint source groups of each
// local join/detach operation on a square grid with free boundaries.
using Word=std::uint32_t;
using Id=std::uint32_t;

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

struct Op {
    std::vector<Id> target, offset, source;
};

std::vector<Op> local_operators(const Basis& basis) {
    const size_t n=basis.words.size();
    std::vector<Id> position(n), next(n), group(n);
    for (Id i=0;i<n;++i) position[i]=i;
    std::vector<Op> result(2*basis.n);
    for (Op& op:result) {
        std::fill(group.begin(),group.end(),UINT32_MAX);
        for (Id i=0;i+1<basis.offset.size();++i) group[position[i]]=i;
        op.offset.push_back(0);
        for (Id t=0;t<n;++t) if (group[t]!=UINT32_MAX) {
            Id i=group[t]; op.target.push_back(t);
            for (Id j=basis.offset[i];j<basis.offset[i+1];++j)
                op.source.push_back(position[basis.parents[j]]);
            op.offset.push_back(op.source.size());
        }
        for(Id i=0;i<n;++i) next[i]=position[basis.back[i]];
        position.swap(next);
    }
    for(Id i=0;i<n;++i) assert(position[i]==i);
    return result;
}
