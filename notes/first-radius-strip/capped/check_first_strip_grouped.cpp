#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

namespace {

using Mask = std::uint32_t;
using Row = std::array<int, 4>;
using PhaseTable = std::array<std::array<Row, 2>, 5>;

// The mismatch factor -q of the mark is common and removed here. The normalized
// transfer pins a stationary phase to the effective bit and negates a switch
// at a flipped site. Four columns suffice for the first-strip residues.
Row normalized_trace(const std::vector<int>& order, Mask flipped) {
    Row trace{};
    for (int start = 0; start < 2; ++start) {
        PhaseTable input{};
        input[0][start][0] = 1;
        for (int site : order) {
            PhaseTable output{};
            const int bit = site % 2;
            const int flip = (flipped >> site) & 1;
            for (int changes = 0; changes <= 4; ++changes) {
                for (int phase = 0; phase < 2; ++phase) {
                    for (int q = 0; q <= 3; ++q) {
                        const int paths = input[changes][phase][q];
                        if (phase == (bit ^ flip)) {
                            output[changes][phase][q] += paths;
                        }
                        const int offset = (1 - phase) != bit;
                        if (changes < 4 && q + offset <= 3) {
                            output[changes + 1][1 - phase][q + offset] += flip ? -paths : paths;
                        }
                    }
                }
            }
            input = output;
        }
        for (int q = 0; q <= 3; ++q) {
            trace[q] += input[4][start][q];
        }
    }
    return trace;
}

struct SubsetTerm {
    Mask sites;
    int max_excess;
    Row by_excess;
};

std::vector<SubsetTerm> subset_terms(int p) {
    const int runs = 2 * p;
    std::vector<int> alternating, sorted;
    for (int site = 0; site < runs; ++site) {
        alternating.push_back(site);
        sorted.push_back(2 * (site % p) + site / p);
    }
    constexpr Row ball_kernel{1, 4, 10, 20};
    std::vector<SubsetTerm> terms;
    for (Mask flipped = 1; flipped < (Mask{1} << runs); flipped += 2) {
        const int size = std::popcount(flipped) - 1;
        if (size < p - 3 || size > p) {
            continue;
        }
        // The alternating trace requires at most four effective changes. Any
        // surviving sorted correction also meets this bound, by its branch table.
        const Mask shifted = (flipped << 1) | (flipped >> (runs - 1));
        const int adjacent = std::popcount(flipped & shifted);
        if (p - size - 1 + adjacent > 2) {
            continue;
        }
        const Row alt = normalized_trace(alternating, flipped);
        const Row srt = normalized_trace(sorted, flipped);
        Row by_excess{};
        bool active = false;
        const int max_excess = p - size;
        for (int excess = 0; excess <= max_excess; ++excess) {
            const int residual = max_excess - excess;
            for (int q = 0; q <= residual; ++q) {
                by_excess[excess] += (alt[q] - srt[q]) * ball_kernel[residual - q];
            }
            active |= by_excess[excess] != 0;
        }
        if (active) {
            terms.push_back({flipped ^ 1u, max_excess, by_excess});
        }
    }
    return terms;
}

struct Group {
    Mask sites{};
    Row values{};
};

struct Stats {
    std::int64_t placements{};
    int smallest_bound = 1000000000;
};

Stats certify(int p, int nonunits, const std::vector<SubsetTerm>& terms) {
    const int runs = 2 * p;
    const Mask limit = Mask{1} << runs;
    // Every nonconstant group includes at most three variable sites. A flat
    // index for their original bit masks avoids hash collisions and sorting.
    std::vector<int> index(limit >> 1, -1);
    Stats stats;
    const int reserve = p * (2 * p * p + 1) / 3;
    for (Mask locations = 0; locations < limit; locations += 2) {
        if (std::popcount(locations) != nonunits) {
            continue;
        }
        Mask reverse = 0;
        for (Mask sites = locations; sites; sites &= sites - 1) {
            reverse |= Mask{1} << (runs - std::countr_zero(sites));
        }
        if (locations > reverse) {
            continue;
        }
        std::vector<Group> groups;
        groups.reserve(1 + nonunits * nonunits);
        int constant = reserve;
        for (const auto& term : terms) {
            const Mask varying = term.sites & locations;
            const int count = std::popcount(varying);
            if (count > term.max_excess) {
                continue;
            }
            if (varying == 0) {
                constant += term.by_excess[0];
                continue;
            }
            int& slot = index[varying >> 1];
            if (slot == -1) {
                slot = static_cast<int>(groups.size());
                Group group;
                group.sites = varying;
                groups.push_back(group);
            }
            for (int excess = count; excess <= term.max_excess; ++excess) {
                groups[slot].values[excess] += term.by_excess[excess];
            }
        }
        int bound = constant;
        for (const auto& group : groups) {
            index[group.sites >> 1] = -1;
            // Every selected nonunit run contributes at least one excess bit.
            // Excess of four or more always contributes zero.
            const auto first = group.values.begin() + std::popcount(group.sites);
            bound += std::min(0, *std::min_element(first, group.values.end()));
        }
        if (bound <= 0) {
            std::cerr << "Nonpositive bound " << bound << " at placement mask " << locations << '\n';
            std::exit(1);
        }
        ++stats.placements;
        stats.smallest_bound = std::min(stats.smallest_bound, bound);
    }
    return stats;
}

} // namespace

int main(int argc, char** argv) {
    const int p = argc > 1 ? std::stoi(argv[1]) : 7;
    const int first = argc > 2 ? std::stoi(argv[2]) : 7;
    const int last = argc > 3 ? std::stoi(argv[3]) : first;
    if (argc > 4 || p < 4 || p > 13 || first < 3 || last < first || last > 2 * p - 1) {
        std::cerr << "Usage: checker [P in 4..13 [MIN_NONUNITS [MAX_NONUNITS]]]\n";
        return 2;
    }
    const auto terms = subset_terms(p);
    for (int h = first; h <= last; ++h) {
        const auto stats = certify(p, h, terms);
        std::cout << "p=" << p << " h=" << h << " terms=" << terms.size()
                  << " placement_representatives=" << stats.placements
                  << " min_bound=" << stats.smallest_bound << std::endl;
    }
    return 0;
}
