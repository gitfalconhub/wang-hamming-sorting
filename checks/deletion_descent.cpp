// Exhaust all cutoff-four sorting-gap slopes, up to rotation and bit swap.
// c++ -std=c++17 -O3 checks/deletion_descent.cpp -o /tmp/descent && /tmp/descent 23
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>

using Table = std::vector<std::vector<int>>;

// Let h_d be the exact-distance-d shell counts. Summing h_{d-1} over
// hypercube neighbors gives d*h_d + (n-d+2)*h_{d-2}, by double counting.
Table gap_table(int n) {
    const int size = 1 << n;
    std::vector<int> shell(size), previous(size), next(size);
    for (int word = 0; word < size; ++word) {
        const int rotated = ((word << 1) & (size - 1)) | (word >> (n - 1));
        shell[word] = __builtin_popcount(word ^ rotated) <= 4;
    }
    Table table = {shell};
    for (int d = 1; 2*d < n; ++d) {
        std::fill(next.begin(), next.end(), 0);
        for (int site = 0; site < n; ++site) {
            const int bit = 1 << site;
            for (int word = 0; word < size; ++word)
                next[word] += shell[word ^ bit];
        }
        for (int word = 0; word < size; ++word)
            next[word] = (next[word] - (n-d+2)*previous[word])/d;
        table.push_back(next);
        for (int word = 0; word < size; ++word)
            table.back()[word] += table[d-1][word];
        previous.swap(shell);
        shell.swap(next);
    }
    for (auto &volume : table) {
        std::vector<int> sorted(n+1);
        for (int w = 0; w <= n; ++w)
            sorted[w] = volume[(1 << w) - 1];
        for (int word = 0; word < size; ++word)
            volume[word] = sorted[__builtin_popcount(word)] - volume[word];
    }
    return table;
}

int main(int argc, char **argv) {
    const int stop = argc > 1 ? std::atoi(argv[1]) : 18;
    if (stop < 4 || stop > 24) return 2;
    Table previous = gap_table(3);
    long long cases = 0, choices = 0;
    for (int n = 4; n <= stop; ++n) {
        const int size = 1 << n, mask = size-1;
        Table current = gap_table(n);
        for (int word = 1; word < mask; ++word) {
            if (__builtin_popcount(word) > n/2) continue;
            int rotation = word;
            bool canonical = true;
            for (int k = 1; k < n; ++k) {
                rotation = ((rotation << 1) & mask) | (rotation >> (n-1));
                if (rotation < word) { canonical = false; break; }
            }
            if (!canonical) continue;
            std::vector<int> starts;
            for (int i = 0; i < n; ++i) {
                const int j = (i+n-1)%n;
                if (((word>>i) & 1) != ((word>>j) & 1))
                    starts.push_back(i);
            }
            if (starts.size() < 4) continue;  // Sorted up to rotation.
            for (int d = 0; 2*d < n-1; ++d) {
                ++cases;
                for (int i : starts) {
                    ++choices;
                    const int shorter = (word & ((1<<i)-1)) | ((word>>(i+1))<<i);
                    if (current[d][word] < previous[d][shorter]) {
                        std::cout << "Negative slope at n=" << n << ", d=" << d
                                  << ", word mask=" << word << ", deletion site=" << i << "\n";
                        return 1;
                    }
                }
            }
        }
        previous.swap(current);
    }
    std::cout << cases << " center/radius cases and " << choices
              << " run deletions through length " << stop << ". All slopes nonnegative.\n";
}
