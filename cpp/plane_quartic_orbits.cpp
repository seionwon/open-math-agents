// Rational isomorphism classes of smooth plane quartics over selected odd prime fields.
// Mark a line, normalize its binary quartic section, and remove translations
// using its two derivatives. Unmark by visiting every projective line.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using Byte = std::uint8_t;
using Index = std::uint32_t;
using Lane = Byte __attribute__((vector_size(16)));
using Form = std::array<Index, 5>; // blocks Z^(4-k) f_k(X,Y), coded in base p
using Matrix = std::array<std::array<int, 3>, 3>;
constexpr int start(int k) { return k * (k + 1) / 2; }
constexpr int at(int x, int y) { return start(x + y) + x; }

template <int p> class Census {
    std::array<int, 17> power{}; // exponents <= 9 used in indices
    std::array<int, p> inv{};
    std::array<std::vector<Lane>, 5> decoded;
    std::array<std::array<std::vector<Index>, p>, 5> scaled;
    using Basis = std::array<Lane, 15>;
    struct FullMap {
        std::array<std::vector<Lane>, 5> data;
        Lane operator()(const Form &f) const {
            return (data[0][f[0]] + data[1][f[1]] + data[2][f[2]] + data[3][f[3]] + data[4][f[4]]) %
                   Byte(p);
        }
    };
    struct BinaryMap {
        std::array<std::vector<std::uint16_t>, 4> data;
        std::array<Lane, 5> quartic_basis;
        Index opposite;
        Byte inverse_scalar4;
    };
    struct Choice {
        Index matrix;
        Byte scale;
    };
    struct Chart {
        int section;
        std::vector<int> rank3;
        std::vector<Index> normal3;
        std::vector<std::vector<std::uint16_t>> translations;
        std::vector<bool> seen;
        size_t key(const Form &f) const {
            int r = rank3[f[3]];
            assert(r >= 0);
            return ((size_t(r) * p * p * p + f[2]) * p * p + f[1]) * p + f[0];
        }
    };

    std::vector<FullMap> translations, lines;
    std::vector<BinaryMap> changes;
    std::array<std::vector<std::vector<Byte>>, 4> scalar_choices;
    std::array<std::array<Byte, 4>, p> z_powers{};
    std::array<std::vector<bool>, 4> normalized;
    std::vector<std::vector<Choice>> choices;
    std::vector<int> section_chart;
    std::vector<Chart> charts;
    std::vector<std::array<int, 3>> points;
    std::vector<std::array<std::array<Byte, 15>, 4>> point_tests;
    std::map<int, std::uint64_t> smooth_classes, smooth_models, all_models;
    std::uint64_t total_classes = 0;
    static constexpr std::uint64_t group_order =
        std::uint64_t(p * p * p - 1) * (p * p * p - p) * (p * p * p - p * p) / (p - 1);

    Index unpack_block(int k, Lane a) const {
        int v = 0;
        for (int j = k; j >= 0; j--)
            v = v * p + a[start(k) + j];
        return v;
    }
    Form blocks(Lane a) const {
        Form out{};
        for (int k = 0; k <= 4; k++)
            out[k] = unpack_block(k, a);
        return out;
    }
    Lane lane(const Form &f) const {
        return decoded[0][f[0]] + decoded[1][f[1]] + decoded[2][f[2]] + decoded[3][f[3]] +
               decoded[4][f[4]];
    }
    void make_decoder() {
        power[0] = 1;
        for (int i = 1; i <= 6; i++)
            power[i] = power[i - 1] * p;
        for (int i = 1; i < p; i++)
            for (int j = 1; j < p; j++)
                if (i * j % p == 1)
                    inv[i] = j;
        for (int k = 0; k <= 4; k++) {
            decoded[k].resize(power[k + 1]);
            for (auto &scale : scaled[k])
                scale.resize(power[k + 1]);
            for (int n = 0; n < power[k + 1]; n++) {
                Lane a{};
                int v = n;
                for (int j = 0; j <= k; j++) {
                    a[start(k) + j] = v % p;
                    v /= p;
                }
                decoded[k][n] = a;
                for (int s = 1; s < p; s++)
                    scaled[k][s][n] = unpack_block(k, a * Byte(s) % Byte(p));
            }
        }
    }
    static Basis basis(const Matrix &mat) {
        Basis images{};
        for (int dx = 0; dx <= 4; dx++)
            for (int dy = 0; dy + dx <= 4; dy++) {
                Lane f{};
                f[0] = 1;
                for (int n = 0; n < 4; n++) {
                    const auto &linear = mat[n < dx ? 0 : (n < dx + dy ? 1 : 2)];
                    std::array<int, 15> out{};
                    for (int x = 0; x <= n; x++)
                        for (int y = 0; y + x <= n; y++) {
                            int c = f[at(x, y)];
                            out[at(x + 1, y)] += linear[0] * c;
                            out[at(x, y + 1)] += linear[1] * c;
                            out[at(x, y)] += linear[2] * c;
                        }
                    for (int j = 0; j < 15; j++)
                        f[j] = out[j] % p;
                }
                images[at(dx, dy)] = f;
            }
        return images;
    }
    std::vector<Lane> block_table(const Basis &images, int k) const {
        std::vector<Lane> table(power[k + 1]);
        for (int j = 0; j <= k; j++)
            for (int d = 1; d < p; d++) {
                Lane add = images[start(k) + j] * Byte(d) % Byte(p);
                for (int low = 0; low < power[j]; low++)
                    table[d * power[j] + low] = (table[low] + add) % Byte(p);
            }
        return table;
    }
    FullMap full_map(const Matrix &m) const {
        FullMap out;
        auto images = basis(m);
        for (int k = 0; k <= 4; k++)
            out.data[k] = block_table(images, k);
        return out;
    }
    void make_group() {
        for (int x = 0; x < p; x++)
            for (int y = 0; y < p; y++) {
                translations.push_back(full_map(Matrix{{{1, 0, x}, {0, 1, y}, {0, 0, 1}}}));
                lines.push_back(full_map(Matrix{{{1, 0, 0}, {0, 1, 0}, {x, y, 1}}}));
                points.push_back({x, y, 1});
            }
        for (int x = 0; x < p; x++) {
            lines.push_back(full_map(Matrix{{{1, 0, 0}, {x, 0, 1}, {0, 1, 0}}}));
            points.push_back({x, 1, 0});
        }
        lines.push_back(full_map(Matrix{{{0, 0, 1}, {1, 0, 0}, {0, 1, 0}}}));
        points.push_back({1, 0, 0});
        using Small = std::array<int, 4>;
        std::map<Small, Index> lookup;
        std::vector<Small> matrices;
        for (int a = 0; a < p; a++)
            for (int b = 0; b < p; b++)
                for (int c = 0; c < p; c++)
                    for (int d = 0; d < p; d++) {
                        if ((a * d - b * c) % p == 0 || (a ? a : (b ? b : (c ? c : d))) != 1)
                            continue;
                        Small v{a, b, c, d};
                        lookup[v] = matrices.size();
                        matrices.push_back(v);
                    }
        for (auto [a, b, c, d] : matrices) {
            auto images = basis(Matrix{{{a, b, 0}, {c, d, 0}, {0, 0, 1}}});
            BinaryMap change;
            for (int k = 0; k < 4; k++) {
                auto table = block_table(images, k);
                change.data[k].resize(table.size());
                for (size_t i = 0; i < table.size(); i++)
                    change.data[k][i] = unpack_block(k, table[i]);
            }
            for (int j = 0; j <= 4; j++)
                change.quartic_basis[j] = images[start(4) + j];
            Small adj{d, (p - b) % p, (p - c) % p, a};
            int first = *std::find_if(adj.begin(), adj.end(), [](int z) { return z != 0; });
            for (int &z : adj)
                z = z * inv[first] % p;
            change.opposite = lookup.at(adj);
            int beta = ((a * d - b * c) % p + p) * inv[first] % p;
            int beta2 = beta * beta % p;
            change.inverse_scalar4 = inv[beta2 * beta2 % p];
            changes.push_back(std::move(change));
        }
        assert(lines.size() * changes.size() * translations.size() * (p - 1) == group_order);
        for (int t = 1; t < p; t++) {
            int z = 1;
            for (int k = 3; k >= 0; k--) {
                z = z * t % p;
                z_powers[t][k] = z;
            }
        }
        for (int k = 0; k <= 3; k++) {
            normalized[k].resize(power[k + 1]);
            normalized[k][0] = true;
            scalar_choices[k].resize(power[k + 1]);
            for (int n = 1; n < power[k + 1]; n++) {
                int a = n;
                while (a >= p)
                    a /= p;
                int least = p;
                for (int t = 1; t < p; t++)
                    least = std::min(least, a * z_powers[t][k] % p);
                normalized[k][n] = a == least;
                for (int t = 1; t < p; t++)
                    if (a * z_powers[t][k] % p == least)
                        scalar_choices[k][n].push_back(t);
            }
        }
    }
    Chart make_chart(int section) {
        Chart chart;
        chart.section = section;
        chart.rank3.assign(power[4], -1);
        chart.translations.resize(power[4]);
        Lane f = decoded[4][section];
        int a = -1, b = -1, dx[4], dy[4];
        for (int j = 0; j < 4; j++) {
            dx[j] = (j + 1) * f[start(4) + j + 1] % p;
            dy[j] = (4 - j) * f[start(4) + j] % p;
            if (a < 0 && (dx[j] || dy[j]))
                a = j;
            else if (a >= 0 && b < 0 && (dx[a] * dy[j] - dy[a] * dx[j]) % p)
                b = j;
        }
        assert(a >= 0);
        for (int n = 0; n < power[4]; n++) {
            Lane g = decoded[3][n];
            int ga = g[start(3) + a], gb = b >= 0 ? g[start(3) + b] : 0;
            if (!ga && !gb && normalized[3][n]) {
                chart.rank3[n] = chart.normal3.size();
                chart.normal3.push_back(n);
            }
            for (int u = 0; u < p; u++)
                for (int v = 0; v < p; v++)
                    if ((ga + u * dx[a] + v * dy[a]) % p == 0 &&
                        (b < 0 || (gb + u * dx[b] + v * dy[b]) % p == 0))
                        chart.translations[n].push_back(u * p + v);
            assert(chart.translations[n].size() == size_t(b < 0 ? p : 1));
        }
        chart.seen.resize(chart.normal3.size() * power[6]);
        return chart;
    }
    void make_charts() {
        int limit = power[5];
        choices.resize(limit);
        section_chart.assign(limit, -1);
        for (int r = 1; r < limit; r++) {
            if (section_chart[r] >= 0)
                continue;
            int id = charts.size();
            charts.push_back(make_chart(r));
            Lane source = decoded[4][r];
            for (const auto &a : changes) {
                Lane out{};
                for (int j = 0; j <= 4; j++)
                    out = (out + (a.quartic_basis[j] * source[start(4) + j]) % Byte(p)) % Byte(p);
                int u = unpack_block(4, out);
                for (int factor = 1; factor < p; factor++) {
                    int h = scaled[4][factor][u];
                    assert(section_chart[h] < 0 || section_chart[h] == id);
                    section_chart[h] = id;
                    choices[h].push_back({a.opposite, Byte(inv[factor] * a.inverse_scalar4 % p)});
                }
            }
        }
    }
    void make_point_tests() {
        auto pw = [](int a, int e) {
            int z = 1;
            while (e-- > 0)
                z = z * a % p;
            return z;
        };
        for (auto [a, b, c] : points) {
            std::array<std::array<Byte, 15>, 4> tab{};
            for (int x = 0; x <= 4; x++)
                for (int y = 0; y + x <= 4; y++) {
                    int z = 4 - x - y, i = at(x, y);
                    tab[0][i] = pw(a, x) * pw(b, y) * pw(c, z) % p;
                    if (x)
                        tab[1][i] = x * pw(a, x - 1) * pw(b, y) * pw(c, z) % p;
                    if (y)
                        tab[2][i] = y * pw(a, x) * pw(b, y - 1) * pw(c, z) % p;
                    if (z)
                        tab[3][i] = z * pw(a, x) * pw(b, y) * pw(c, z - 1) % p;
                }
            point_tests.push_back(tab);
        }
    }
    std::pair<int, bool> rational_points(Lane f) const {
        int n = 0;
        bool singular = false;
        for (const auto &tab : point_tests) {
            auto eval = [&](int d) {
                int s = 0;
                for (int i = 0; i < 15; i++)
                    s += tab[d][i] * f[i];
                return s % p;
            };
            if (eval(0) == 0) {
                n++;
                if (eval(1) == 0 && eval(2) == 0 && eval(3) == 0)
                    singular = true;
            }
        }
        return {n, singular};
    }
    bool smooth(Lane f) const {
        // A complete intersection of three cubics has socle degree 6.
        // Its degree-7 quotient is zero iff the gradients have no projective zero.
        using Row = std::array<Byte, 36>;
        std::array<Row, 36> piv{};
        int rank = 0;
        for (int d = 0; d < 3; d++)
            for (int u = 0; u <= 4; u++)
                for (int v = 0; u + v <= 4; v++) {
                    Row row{};
                    for (int x = 0; x <= 4; x++)
                        for (int y = 0; x + y <= 4; y++) {
                            int z = 4 - x - y, m = d == 0 ? x : (d == 1 ? y : z);
                            if (m)
                                row[at(x - (d == 0) + u, y - (d == 1) + v)] = m * f[at(x, y)] % p;
                        }
                    for (int i = 0; i < 36; i++)
                        if (row[i]) {
                            if (!piv[i][i]) {
                                int c = inv[row[i]];
                                for (int j = i; j < 36; j++)
                                    piv[i][j] = row[j] * c % p;
                                if (++rank == 36)
                                    return true;
                                break;
                            }
                            int c = p - row[i];
                            for (int j = i; j < 36; j++)
                                row[j] = (row[j] + c * piv[i][j]) % p;
                        }
                }
        return false;
    }
    int visit(const Form &f, int source_chart, size_t source_key) {
        int stabilizer = 0;
        for (const auto &line : lines) {
            Form h = blocks(line(f));
            if (!h[4])
                continue;
            int ch = section_chart[h[4]];
            auto &chart = charts[ch];
            for (const auto &z : choices[h[4]]) {
                const auto &a = changes[z.matrix];
                Form g;
                for (int k = 0; k < 4; k++)
                    g[k] = scaled[k][z.scale][a.data[k][h[k]]];
                g[4] = chart.section;
                for (int tr : chart.translations[g[3]]) {
                    Form w = blocks(translations[tr](g));
                    int lead = 3;
                    while (lead >= 0 && !w[lead])
                        lead--;
                    if (lead < 0) {
                        size_t key = chart.key(w);
                        chart.seen[key] = true;
                        if (ch == source_chart && key == source_key)
                            stabilizer += p - 1;
                        continue;
                    }
                    for (Byte t : scalar_choices[lead][w[lead]]) {
                        Form scaled_form = w;
                        for (int k = 0; k <= lead; k++)
                            scaled_form[k] = scaled[k][z_powers[t][k]][w[k]];
                        size_t key = chart.key(scaled_form);
                        chart.seen[key] = true;
                        if (ch == source_chart && key == source_key)
                            stabilizer++;
                    }
                }
            }
        }
        return stabilizer;
    }
    static std::uint64_t choose(int n, int k) {
        if (k > n)
            return 0;
        std::uint64_t b = 1;
        for (int i = 1; i <= k; i++)
            b = b * (n - i + 1) / i;
        return b;
    }

  public:
    void run() {
        make_decoder();
        make_group();
        make_charts();
        make_point_tests();
        for (size_t ch = 0; ch < charts.size(); ch++) {
            auto &chart = charts[ch];
            for (int f3 : chart.normal3)
                for (int f2 = 0; f2 < power[3]; f2++) {
                    if (!f3 && !normalized[2][f2])
                        continue;
                    for (int f1 = 0; f1 < power[2]; f1++) {
                        if (!f3 && !f2 && !normalized[1][f1])
                            continue;
                        for (int f0 = 0; f0 < p; f0++) {
                            if (!f3 && !f2 && !f1 && !normalized[0][f0])
                                continue;
                            Form f = {Index(f0), Index(f1), Index(f2), Index(f3),
                                      Index(chart.section)};
                            size_t key = chart.key(f);
                            if (chart.seen[key])
                                continue;
                            int aut = visit(f, ch, key);
                            assert(aut > 0 && group_order % aut == 0);
                            auto [count, singular] = rational_points(lane(f));
                            int trace = p + 1 - count;
                            all_models[trace] += group_order / aut;
                            total_classes++;
                            if (!singular && smooth(lane(f))) {
                                smooth_classes[trace]++;
                                smooth_models[trace] += group_order / aut;
                            }
                        }
                    }
                }
            std::cerr << "p=" << p << " chart " << ch + 1 << "/" << charts.size()
                      << " classes visited " << total_classes << "\n";
        }
        // Up to five distinct rational points impose independent quartic conditions.
        // The factorial moments of the complete census therefore have closed forms.
        for (int j = 0; j <= 5; j++) {
            __uint128_t got = 0, want = 1;
            for (auto [t, n] : all_models)
                got += __uint128_t(n) * choose(p + 1 - t, j);
            for (int i = 0; i < 15 - j; i++)
                want *= p;
            want = (want - 1) / (p - 1) * choose(p * p + p + 1, j);
            assert(got == want);
        }
        std::cout << "field,trace,smooth_classes,smooth_projective_models,all_projective_models\n";
        for (auto [t, m] : all_models)
            std::cout << p << "," << t << "," << smooth_classes[t] << "," << smooth_models[t] << ","
                      << m << "\n";
    }
};

int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    switch (std::stoi(argv[1])) {
    case 3:
        Census<3>().run();
        break;
    case 5:
        Census<5>().run();
        break;
    case 7:
        Census<7>().run();
        break;
    case 11:
        Census<11>().run();
        break;
    case 13:
        Census<13>().run();
        break;
    default:
        return 2;
    }
}
