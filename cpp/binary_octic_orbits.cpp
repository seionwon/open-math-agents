// Count both rational twists of every squarefree binary octic branch orbit.
// A rational point at infinity yields degree 7 or 8. Translation pins the
// penultimate coefficient to zero whenever the affine degree is a unit.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>

template <int p> struct CountOctics {
    using F = std::array<int, 9>;
    std::array<int, p> inv{}, chi{};
    std::array<int, 9> powers{};
    struct Map {
        std::array<F, 9> col{};
        F operator()(const F &f) const {
            F out{};
            for (int i = 0; i < 9; i++)
                for (int j = 0; j < 9; j++)
                    out[j] += f[i] * col[i][j];
            for (auto &u : out)
                u %= p;
            return out;
        }
    };
    std::vector<Map> lines, translations;
    std::array<std::array<F, p>, 9> scales{};
    std::array<std::vector<bool>, 9> seen;
    std::map<int, int64_t> classes, mass, independent;
    static int mod(int z) {
        z %= p;
        return z < 0 ? z + p : z;
    }
    static int degree(const F &f) {
        for (int i = 8; i >= 0; i--)
            if (f[i])
                return i;
        return -1;
    }
    static Map make_map(int a, int b, int c, int d) {
        Map m;
        for (int j = 0; j <= 8; j++) {
            F v{};
            v[0] = 1;
            for (int k = 0; k < 8; k++) {
                int x = k < j ? a : c, z = k < j ? b : d;
                for (int i = k + 1; i >= 0; i--)
                    v[i] = ((i ? v[i - 1] * x : 0) + v[i] * z) % p;
            }
            m.col[j] = v;
        }
        return m;
    }
    static int key(const F &f, int d) {
        int id = 0;
        for (int j = d - 1 - (d % p != 0); j >= 0; j--)
            id = p * id + f[j];
        return id;
    }
    static F form(int id, int d) {
        F f{};
        for (int j = 0; j < d; j++) {
            f[j] = id % p;
            id /= p;
        }
        f[d] = 1;
        return f;
    }
    bool squarefree(F a) const {
        F b{};
        for (int i = 1; i <= 8; i++)
            b[i - 1] = i * a[i] % p;
        int db = degree(b);
        while (db > 0) {
            for (int i = degree(a); i >= db; i--)
                if (a[i]) {
                    int z = a[i] * inv[b[db]] % p;
                    for (int j = 0; j <= db; j++)
                        a[j + i - db] = mod(a[j + i - db] - z * b[j]);
                }
            std::swap(a, b);
            db = degree(b);
        }
        return db == 0;
    }
    int trace(const F &f) const {
        int sum = chi[f[8]];
        for (int x = 0; x < p; x++) {
            int z = 0;
            for (int i = 8; i >= 0; i--)
                z = (z * x + f[i]) % p;
            sum += chi[z];
        }
        return -sum;
    }
    void orbit(const F &f, int d, int source) {
        int t = trace(f), stabilizer = 0;
        bool self_twist = false;
        for (const auto &line : lines) {
            F h = line(f);
            int e = degree(h);
            assert(e >= 7);
            int lead = h[e];
            for (auto &z : h)
                z = z * inv[lead] % p;
            bool pinned = e % p != 0;
            int u = pinned ? mod(-h[e - 1] * inv[e % p]) : 0;
            for (int j = 0; j < (pinned ? 1 : p); j++) {
                F g = translations[u + j](h);
                assert(!pinned || g[e - 1] == 0);
                for (int s = 1; s < p; s++) {
                    F v = g;
                    for (int i = 0; i < e; i++)
                        v[i] = g[i] * scales[e][s][i] % p;
                    int id = key(v, e);
                    seen[e][id] = true;
                    if (e == d && id == source) {
                        stabilizer++;
                        // The new leading coefficient was lead*s^e.
                        if (chi[lead] * (e % 2 ? chi[s] : 1) < 0)
                            self_twist = true;
                    }
                }
            }
        }
        int group = p * (p * p - 1);
        assert(stabilizer > 0 && group % stabilizer == 0);
        int orbit_size = group / stabilizer;
        mass[t] += orbit_size;
        mass[-t] += orbit_size;
        classes[t]++;
        if (self_twist)
            assert(t == 0);
        else
            classes[-t]++;
    }
    void run() {
        powers[0] = 1;
        for (int i = 1; i <= 8; i++)
            powers[i] = powers[i - 1] * p;
        chi.fill(-1);
        chi[0] = 0;
        for (int a = 1; a < p; a++) {
            chi[a * a % p] = 1;
            for (int b = 1; b < p; b++)
                if (a * b % p == 1)
                    inv[a] = b;
        }
        for (int d : {7, 8}) {
            seen[d].resize(powers[d - (d % p != 0)]);
            for (int s = 1; s < p; s++) {
                scales[d][s][d] = 1;
                for (int j = d - 1; j >= 0; j--)
                    scales[d][s][j] = scales[d][s][j + 1] * inv[s] % p;
            }
        }
        for (int a = 0; a < p; a++) {
            translations.push_back(make_map(1, a, 0, 1));
            lines.push_back(make_map(a, 1, 1, 0));
        }
        lines.push_back(make_map(1, 0, 0, 1));
        for (int d : {7, 8})
            for (int id = 0; id < int(seen[d].size()); id++) {
                if (seen[d][id])
                    continue;
                F f = form(id, d);
                if (squarefree(f))
                    orbit(f, d, id);
            }
        // A separate coefficient enumeration has fixed infinity and only uses
        // translations. It independently gives the identity part of Burnside.
        for (int d : {7, 8})
            for (int id = 0; id < int(seen[d].size()); id++) {
                F f = form(id, d);
                if (squarefree(f)) {
                    int t = trace(f), translations_per_form = d % p ? p : 1;
                    independent[t] += translations_per_form;
                    independent[-t] += translations_per_form;
                }
            }
        assert(mass == independent);
        int64_t total = 0;
        std::cout << "field,trace,classes,normalized_models\n";
        for (auto [t, c] : classes) {
            assert(classes.at(-t) == c);
            total += mass[t];
            std::cout << p << "," << t << "," << c << "," << mass[t] << "\n";
        }
        assert(total == int64_t(2) * (powers[8] - powers[6]));
    }
};
int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    switch (std::stoi(argv[1])) {
    case 3:
        CountOctics<3>().run();
        break;
    case 5:
        CountOctics<5>().run();
        break;
    case 7:
        CountOctics<7>().run();
        break;
    case 11:
        CountOctics<11>().run();
        break;
    case 13:
        CountOctics<13>().run();
        break;
    default:
        return 2;
    }
}
