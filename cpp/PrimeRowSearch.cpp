#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

// Search for collisions when a row may use other distinct primes, as a test
// of the arithmetic assumptions in OEIS A369833.
template <std::size_t N>
void scan(const std::vector<int>& primes, unsigned wanted) {
    using Row = std::array<int, N>;
    Row permutation{};
    std::iota(permutation.begin(), permutation.end(), 0);
    std::vector<Row> permutations, terms;
    do {
        permutations.push_back(permutation);
        Row distances{};
        for (std::size_t i = 0; i < N; ++i)
            distances[i] = std::abs(permutation[i] - static_cast<int>(i));
        terms.push_back(distances);
    } while (std::next_permutation(permutation.begin(), permutation.end()));
    unsigned found = 0;
    std::uint64_t sets = 0;
    Row subset{};
    std::vector<std::pair<std::uint64_t,unsigned>> results(permutations.size());
    auto visit = [&](auto&& self, std::size_t depth, std::size_t next) -> void {
        if (found >= wanted) return;
        if (depth != N) {
            for (std::size_t j = next; j + N - depth <= primes.size(); ++j) {
                subset[depth] = primes[j];
                self(self, depth + 1, j + 1);
                if (found >= wanted) return;
            }
            return;
        }
        ++sets;
        for (unsigned order = 0; order < permutations.size(); ++order) {
            Row row{};
            for (std::size_t i = 0; i < N; ++i) row[i] = subset[permutations[order][i]];
            std::uint64_t sum = 0;
            for (const auto& indices : terms) {
                std::uint64_t value = 1;
                for (int j : indices) value *= row[j];
                sum += value;
            }
            results[order] = {sum,order};
        }
        std::sort(results.begin(), results.end());
        for (unsigned j = 1; j < results.size(); ++j) {
            if (results[j-1].first != results[j].first) continue;
            std::cout << "order " << N << ", equal permanent " << results[j].first << ", rows";
            for (unsigned ix : {results[j-1].second, results[j].second}) {
                std::cout << " [";
                for (std::size_t k=0;k<N;++k) {
                    if (k) std::cout << ',';
                    std::cout << subset[permutations[ix][k]];
                }
                std::cout << ']';
            }
            std::cout << std::endl;
            if (++found >= wanted) break;
        }
    };
    visit(visit, 0, 0);
    std::cout << "order " << N << ", tested " << sets << " prime sets from the first "
              << primes.size() << " primes, found " << found << " collisions" << std::endl;
}

int main() {
    std::vector<int> primes;
    for (int x = 2; primes.size() < 220; ++x) {
        bool prime = true;
        for (int p : primes) {
            if (p*p > x) break;
            if (x%p == 0) { prime = false; break; }
        }
        if (prime) primes.push_back(x);
    }
    scan<3>(primes, 4);
    primes.resize(62);
    scan<4>(primes, 4);
    primes.resize(23);
    scan<5>(primes, 4);
}
