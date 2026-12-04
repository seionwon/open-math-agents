// Enumerate orientable rotation systems of a connected labelled multigraph.
// Input lines: vertex_count edge_count followed by unordered endpoint pairs.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
struct Census {
    int n, m;
    vector<vector<int>> incident;
    vector<int> next, face, degree, color;
    vector<unsigned> neighbors;
    map<pair<int, int>, uint64_t> counts;

    bool paint(int remaining, int used, int limit) {
        if (remaining == 0) return true;
        int chosen = -1, best = -1, tie = -1;
        unsigned banned = 0;
        for (int u=0; u<(int)color.size(); ++u) {
            if (color[u] != -1) continue;
            unsigned mask = neighbors[u], forbidden = 0;
            while (mask) {
                int v = __builtin_ctz(mask);
                mask &= mask-1;
                if (color[v] != -1) forbidden |= 1u << color[v];
            }
            int saturation = __builtin_popcount(forbidden);
            if (saturation > best || (saturation == best && degree[u] > tie)) {
                chosen = u; best = saturation; tie = degree[u]; banned = forbidden;
            }
        }
        for (int c=0; c<min(used+1,limit); ++c) {
            if (banned & (1u << c)) continue;
            color[chosen] = c;
            if (paint(remaining-1,max(used,c+1),limit)) return true;
        }
        color[chosen] = -1;
        return false;
    }

    void record() {
        fill(face.begin(),face.end(),-1);
        int f = 0;
        for (int i=0; i<2*m; ++i) {
            if (face[i] != -1) continue;
            for (int j=i; face[j] == -1; j=next[j^1]) face[j] = f;
            ++f;
        }
        int genus = (2-n+m-f)/2;
        for (int i=0; i<2*m; i+=2) {
            if (face[i] == face[i+1]) {
                ++counts[{genus,0}];
                return;
            }
        }
        neighbors.assign(f,0);
        degree.assign(f,0);
        for (int i=0; i<2*m; i+=2) {
            int a=face[i], b=face[i+1];
            neighbors[a] |= 1u << b;
            neighbors[b] |= 1u << a;
        }
        for (int i=0; i<f; ++i) degree[i] = __builtin_popcount(neighbors[i]);
        for (int k=1; k<=f; ++k) {
            color.assign(f,-1);
            if (paint(f,0,k)) { ++counts[{genus,k}]; return; }
        }
    }

    void rotate(int vertex) {
        if (vertex == n) { record(); return; }
        auto &darts = incident[vertex];
        do {
            for (int i=0; i<(int)darts.size(); ++i)
                next[darts[i]] = darts[(i+1)%darts.size()];
            rotate(vertex+1);
        } while (next_permutation(darts.begin()+1,darts.end()));
    }

    bool run(istream &input) {
        if (!(input >> n >> m)) return false;
        if (n<1 || m<1 || m+2-n>30 || m>45) throw runtime_error("unsupported map size");
        incident.assign(n,{});
        for (int i=0; i<m; ++i) {
            int u,v; if (!(input >> u >> v) || min(u,v)<0 || max(u,v)>=n) throw runtime_error("invalid edge");
            incident[u].push_back(2*i); incident[v].push_back(2*i+1);
        }
        vector<bool> seen(n);
        vector<int> queue{0}, owner(2*m);
        for (int u=0; u<n; ++u) for (int h:incident[u]) owner[h]=u;
        seen[0]=true;
        for (size_t i=0; i<queue.size(); ++i) for (int h:incident[queue[i]]) {
            int v=owner[h^1]; if (!seen[v]) { seen[v]=true; queue.push_back(v); }
        }
        if ((int)queue.size()!=n) throw runtime_error("disconnected graph");
        next.resize(2*m); face.resize(2*m); counts.clear();
        rotate(0);
        return true;
    }
};
int main() {
    ios::sync_with_stdio(false);
    string line;
    while (getline(cin,line)) {
        if (line.empty() || line[0]=='#') continue;
        istringstream input(line);
        Census census;
        if (!census.run(input)) continue;
        cout << line << " |";
        for (const auto &[key,count]:census.counts) cout << ' ' << key.first << ',' << key.second << ',' << count;
        cout << '\n' << flush;
    }
}
