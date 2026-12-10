#define main capped_neutral_main
#include "check_capped_neutral.cpp"
#undef main

#include <cassert>
#include <cstdint>
#include <functional>
#include <unordered_map>

namespace {

using Vector = std::vector<int>;

void weak_compositions(int total, int slots, const std::function<void(const Vector&)>& visit) {
    Vector parts(slots);
    auto enumerate = [&](auto& recurse, int index, int remaining) -> void {
        if (index + 1 == slots) {
            parts[index] = remaining;
            visit(parts);
            return;
        }
        for (int value = 0; value <= remaining; ++value) {
            parts[index] = value;
            recurse(recurse, index + 1, remaining - value);
        }
    };
    enumerate(enumerate, 0, total);
}

Integer choose_small(int n, int k) {
    if (n < k) {
        return 0;
    }
    Integer result = 1;
    for (int j = 1; j <= k; ++j) {
        result = result * (n + 1 - j) / j;
    }
    return result;
}

std::uint64_t index_key(const Vector& multi_index) {
    std::uint64_t key = 0;
    for (std::size_t i = 0; i < multi_index.size(); ++i) {
        key |= static_cast<std::uint64_t>(multi_index[i]) << (3 * i);
    }
    return key;
}

// Pure four-change cumulative marked increment in the chosen order.
Integer one_order(const Profile& profile, int radius, bool sorted) {
    Integer answer = 0;
    const int runs = static_cast<int>(profile.size());
    for (int start = 0; start < 2; ++start) {
        Table first{}, second{};
        auto* input = &first;
        auto* output = &second;
        (*input)[0][start][0] = 1;
        for (int position = 0; position < runs; ++position) {
            const int run = sorted ? (position % (runs / 2)) * 2 + position / (runs / 2) : position;
            for (auto& changes : *output) {
                for (auto& phase : changes) {
                    std::fill(phase.begin(), phase.begin() + radius + 1, 0);
                }
            }
            append_run(*output, *input, profile[run], 1 - run % 2, run == 0, radius, false, false);
            std::swap(input, output);
        }
        const auto& row = (*input)[4][start];
        answer += std::accumulate(row.begin(), row.begin() + radius + 1, Integer{0});
    }
    return answer;
}

struct Term {
    int source;
    Integer multiplier;
};

struct Grid {
    std::vector<Vector> indices;
    Vector degrees;
    std::unordered_map<std::uint64_t, int> index_of;
    std::vector<std::vector<Term>> difference;

    Grid(int parts, int maximum_degree) {
        for (int degree = 0; degree <= maximum_degree; ++degree) {
            weak_compositions(degree, parts, [&](const Vector& index) {
                index_of.emplace(index_key(index), static_cast<int>(indices.size()));
                indices.push_back(index);
                degrees.push_back(degree);
            });
        }
        difference.resize(indices.size());
        for (std::size_t index = 0; index < indices.size(); ++index) {
            const auto& alpha = indices[index];
            Vector beta(parts);
            auto build = [&](auto& recur, int coordinate, Integer multiplier) -> void {
                if (coordinate == parts) {
                    difference[index].push_back({index_of.at(index_key(beta)), multiplier});
                    return;
                }
                for (int j = 0; j <= alpha[coordinate]; ++j) {
                    beta[coordinate] = j;
                    const Integer sign = (alpha[coordinate] - j) % 2 == 0 ? 1 : -1;
                    recur(recur, coordinate + 1,
                          multiplier * sign * choose_small(alpha[coordinate], j));
                }
            };
            build(build, 0, 1);
        }
    }
};

struct SparseStats {
    Integer skeletons = 0;
    Integer representatives = 0;
    Integer baselines = 0;
    Integer tested_coefficients = 0;
    Integer min_value = std::numeric_limits<Integer>::max();
    Integer min_coefficient = std::numeric_limits<Integer>::max();
};

Integer sorted_polynomial(Integer p, int long_same, int twos_same) {
    const auto count = [&](int omissions, int excess) -> Integer {
        const int selected_nonunits = excess;
        const int omitted_units = omissions - long_same + selected_nonunits;
        if (omitted_units < 0) {
            return 0;
        }
        const int units = static_cast<int>(p) - 1 - long_same;
        const Integer choices = excess == 0 ? 1 : twos_same;
        return choices * choose_small(units, omitted_units);
    };
    return p * (2 * p * p + 1) / 3
           + (2 * p - 4) * count(0, 0)
           + (2 * p - 8) * count(1, 0) - count(1, 1)
           - 4 * count(2, 0) - count(2, 1);
}

// Unit pairs can be inserted in any gap, with each gap's parity fixed by its neighbors.
void check_sparse_skeleton(const Grid& grid, const Vector& lengths, const Vector& colors,
                           int multiplicity, SparseStats& stats) {
    const int special_count = static_cast<int>(lengths.size());
    Vector gap_parities(special_count);
    int first_half_runs = special_count;
    int long_same = 0;
    int twos_same = 0;
    for (int position = 0; position < special_count; ++position) {
        const auto color = colors[position];
        gap_parities[position] = color == colors[(position + 1) % special_count];
        first_half_runs += gap_parities[position];
        if (position > 0 && color == 0) {
            ++long_same;
            twos_same += lengths[position] == 2;
        }
    }
    assert(first_half_runs % 2 == 0);
    first_half_runs /= 2;
    const int minimum_total = std::max(0, 4 - first_half_runs);
    stats.skeletons += multiplicity;
    ++stats.representatives;

    auto profile_at = [&](const Vector& base, const Vector& offset) {
        Profile profile;
        for (int position = 0; position < special_count; ++position) {
            profile.push_back(lengths[position]);
            profile.insert(profile.end(), 2 * (base[position] + offset[position]) + gap_parities[position], 1);
        }
        return profile;
    };

    // Independently replay five sorted values for the claimed cubic sorted polynomial.
    for (int shift = 0; shift <= 4; ++shift) {
        Vector sample(special_count);
        sample[0] = minimum_total + shift;
        const int p = first_half_runs + sample[0];
        const Profile profile = profile_at(sample, grid.indices[0]);
        assert(sorted_polynomial(p, long_same, twos_same) == one_order(profile, p + 1, true));
    }

    weak_compositions(minimum_total, special_count, [&](const Vector& base) {
        stats.baselines += multiplicity;
        const auto p = first_half_runs + minimum_total;
        std::array<Integer, 5> sorted{};
        for (int degree = 0; degree <= 4; ++degree) {
            for (int j = 0; j <= degree; ++j) {
                const Integer sign = (degree - j) % 2 == 0 ? 1 : -1;
                sorted[degree] += sign * choose_small(degree, j) * sorted_polynomial(p + j, long_same, twos_same);
            }
        }
        std::vector<Integer> original_values(grid.indices.size());
        for (std::size_t index = 0; index < grid.indices.size(); ++index) {
            const auto profile = profile_at(base, grid.indices[index]);
            original_values[index] = one_order(profile, p + grid.degrees[index] + 1, false);
        }
        for (std::size_t index = 0; index < grid.indices.size(); ++index) {
            Integer coefficient = sorted[grid.degrees[index]];
            for (const auto& [source, multiplier] : grid.difference[index]) {
                coefficient -= original_values[source] * multiplier;
            }
            stats.tested_coefficients += multiplicity;
            stats.min_coefficient = std::min(stats.min_coefficient, coefficient);
            if (index == 0) {
                stats.min_value = std::min(stats.min_value, coefficient);
            }
            if (coefficient < 0 || (index == 0 && coefficient == 0)) {
                std::cerr << "failed coefficient=" << coefficient << " profile=";
                print_profile(profile_at(base, grid.indices[0]));
                std::cout << " index=";
                print_profile(grid.indices[index]);
                std::cout << std::endl;
                std::exit(1);
            }
        }
    });
}

} // namespace

int main(int argc, char** argv) {
    const int minimum_nonunits = argc > 1 ? std::stoi(argv[1]) : 1;
    const int maximum_nonunits = argc > 2 ? std::stoi(argv[2]) : 4;
    const int minimum_excess = argc > 3 ? std::stoi(argv[3]) : 8;
    const int maximum_degree = argc > 4 ? std::stoi(argv[4]) : 4;
    const bool round_four = argc == 6 && std::string(argv[5]) == "--round-four";
    if (argc > 6 || (argc == 6 && !round_four) || minimum_nonunits < 1 || maximum_nonunits > 8 ||
        minimum_nonunits > maximum_nonunits || minimum_excess < 3 ||
        (maximum_degree != 3 && maximum_degree != 4)) {
        std::cerr << "Usage: checker MIN_NONUNITS MAX_NONUNITS [MIN_EXCESS [DEGREE [--round-four]]]\n";
        return 2;
    }
    for (int nonunits = minimum_nonunits; nonunits <= maximum_nonunits; ++nonunits) {
        Grid grid(nonunits + 1, maximum_degree);
        SparseStats stats;
        Vector lengths(nonunits + 1, 1), colors(nonunits + 1, 0);
        auto enumerate = [&](auto& recur, int position, int excess) -> void {
            if (excess + 4 * (nonunits + 1 - position) < minimum_excess) {
                return;
            }
            if (position > nonunits) {
                int multiplicity = 1;
                if (maximum_degree == 3) {
                    // Reversal preserves the trace and permutes the gap variables.
                    for (int left = 1, right = nonunits; left < right; ++left, --right) {
                        const int forward = 2 * lengths[left] + colors[left];
                        const int reflected = 2 * lengths[right] + colors[right];
                        if (forward > reflected) {
                            return;
                        }
                        if (forward < reflected) {
                            multiplicity = 2;
                            break;
                        }
                    }
                }
                check_sparse_skeleton(grid, lengths, colors, multiplicity, stats);
                return;
            }
            for (int length = 2; length <= 5; ++length) {
                if (round_four && length == 4) {
                    continue;
                }
                lengths[position] = length;
                for (int color : {0, 1}) {
                    colors[position] = color;
                    recur(recur, position + 1, excess + length - 1);
                }
            }
        };
        enumerate(enumerate, 1, 0);
        if (stats.skeletons == 0) {
            continue;
        }
        std::cout << "nonunits=" << nonunits << " minimum_excess=" << minimum_excess
                  << " degree=" << maximum_degree << " round_four=" << round_four
                  << " skeletons=" << stats.skeletons
                  << " representatives=" << stats.representatives << " baselines=" << stats.baselines
                  << " coefficients=" << stats.tested_coefficients << " min_value=" << stats.min_value
                  << " min_coefficient=" << stats.min_coefficient << std::endl;
    }
}
