#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

// Generate unlabeled pairings on linearly ordered positions. Removing the
// partner of the last position is a unique inverse to the insertion step.
struct Chord { int left; int right; };

bool rank_at_most_one(const std::vector<Chord>& word) {
    const int n = static_cast<int>(word.size());
    std::vector<int> entry(n * n);
    for (int i = 0; i < n; ++i) {
        const auto a = word[i];
        for (int j = 0; j < n; ++j) {
            const auto b = word[j];
            entry[n*i+j] = (a.left < b.left && b.left < a.right)
                         + (a.left < b.right && b.right < a.right);
        }
    }
    for (int r = 0; r < n; ++r) {
        for (int s = r+1; s < n; ++s) {
            int first = 0, second = 0;
            for (int t = 0; t < n; ++t) {
                if (t == r || t == s) continue;
                const int x = entry[n*r+t], y = entry[n*s+t];
                if (first*y != second*x) return false;
                if (first == 0 && second == 0) { first=x; second=y; }
            }
        }
    }
    return true;
}

void extend(const std::vector<Chord>& word, int maximum,
            std::vector<std::uint64_t>& totals) {
    const int n = static_cast<int>(word.size());
    ++totals[n];
    if (n == maximum) return;
    std::vector<Chord> child(n+1);
    for (int insert = 0; insert <= 2*n; ++insert) {
        for (int i = 0; i < n; ++i) {
            const auto [l,r] = word[i];
            child[i] = {l + (l >= insert), r + (r >= insert)};
        }
        child[n] = {insert, 2*n+1};
        if (rank_at_most_one(child)) extend(child,maximum,totals);
    }
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    int n = std::atoi(argv[1]);
    if (n < 0 || n > 20) return 2;
    std::vector<std::uint64_t> totals(n+1);
    extend({},n,totals);
    for (int i = 0; i <= n; ++i) std::cout << i << ' ' << totals[i] << '\n';
}
