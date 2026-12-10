#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using Integer = std::int64_t;
using Profile = std::vector<int>;

constexpr int max_radius = 128;
constexpr int max_changes = 4;
using Row = std::array<Integer, max_radius + 1>;
using Table = std::array<std::array<Row, 2>, max_changes + 1>;
using Radii = std::array<Row, max_changes + 1>;

// Add p(q) q^offset to the output, truncated at the search boundary.
void add_shift(Row& output, const Row& source, int offset, int sign, int bound) {
    for (int distance = offset; distance <= bound; ++distance) {
        output[distance] += sign * source[distance - offset];
    }
}

// Add p(q) (1+q+...+q^(terms-1)) q^offset using a running sum.
void add_interval(Row& output, const Row& source, int offset, int terms, int bound) {
    if (terms == 0) {
        return;
    }
    Integer window = 0;
    for (int distance = offset; distance <= bound; ++distance) {
        window += source[distance - offset];
        if (distance >= offset + terms) {
            window -= source[distance - offset - terms];
        }
        output[distance] += window;
    }
}

// In a neutral run, a candidate makes zero or one change, or exactly two
// with the first change at entry. Enumerating the location of the other
// change gives a geometric count in the distance variable for each case.
// For the marked run the two length choices have the ordinary transfers.
void append_run(Table& output, const Table& input, int length, int bit,
                bool marked, int bound, bool include_two_changes, bool switched_mark_only) {
    for (int changes = 0; changes <= max_changes; ++changes) {
        for (int previous = 0; previous < 2; ++previous) {
            const Row& source = input[changes][previous];
            const bool mismatch = previous != bit;
            if (marked) {
                if (mismatch && !switched_mark_only) {
                    add_shift(output[changes][previous], source, 2, 1, bound);
                    add_shift(output[changes][previous], source, 1, -1, bound);
                }
                if (changes < max_changes) {
                    add_shift(output[changes + 1][1 - previous], source,
                              1 + (1 - previous != bit), 1, bound);
                }
                if (include_two_changes && !switched_mark_only && changes + 2 <= max_changes) {
                    add_shift(output[changes + 2][previous], source, 1, 1, bound);
                }
            } else {
                add_shift(output[changes][previous], source, mismatch ? length : 0, 1, bound);
                if (changes < max_changes) {
                    add_interval(output[changes + 1][1 - previous], source,
                                 1 - previous != bit, length, bound);
                }
                if (include_two_changes && changes + 2 <= max_changes) {
                    add_interval(output[changes + 2][previous], source, 1, length - 1, bound);
                }
            }
        }
    }
}

Radii evaluate(const Profile& profile, int bound, bool include_two_changes = true,
               bool switched_mark_only = false) {
    Radii answer{};
    const int runs = static_cast<int>(profile.size());
    for (bool sorted : {false, true}) {
        const int sign = sorted ? 1 : -1;
        for (int start = 0; start < 2; ++start) {
            Table first{};
            Table second{};
            Table* input = &first;
            Table* output = &second;
            first[0][start][0] = 1;
            for (int index = 0; index < runs; ++index) {
                const int run = sorted ? (index % (runs / 2)) * 2 + index / (runs / 2) : index;
                for (auto& changes : *output) {
                    for (auto& last : changes) {
                        std::fill(last.begin(), last.begin() + bound + 1, 0);
                    }
                }
                append_run(*output, *input, profile[run], 1 - run % 2, run == 0, bound,
                           include_two_changes, switched_mark_only);
                std::swap(input, output);
            }
            for (int changes = 0; changes <= max_changes; changes += 2) {
                Integer total = 0;
                for (int distance = 0; distance <= bound; ++distance) {
                    total += (*input)[changes][start][distance];
                    answer[changes][distance] += sign * total;
                }
            }
        }
    }
    return answer;
}

Integer slope(const Radii& values, int radius) {
    return values[0][radius] + values[2][radius] + values[4][radius];
}

void print_profile(const Profile& profile) {
    std::cout << '(';
    for (std::size_t index = 0; index < profile.size(); ++index) {
        std::cout << (index ? "," : "") << profile[index];
    }
    std::cout << ')';
}

struct Minimum {
    Integer value = std::numeric_limits<Integer>::max();
    Profile profile;

    void update(Integer candidate, const Profile& runs) {
        if (candidate < value) {
            value = candidate;
            profile = runs;
        }
    }
};

struct Search {
    bool negative_jump_four = false;
    bool decreasing_radius = false;
    bool concentrating_increases = false;
    bool minimum_not_concentrated = false;
    bool minimum_not_saturated = false;
    bool not_unimodal = false;
    bool negative_with_switched_mark = false;
    bool negative_with_fixed_mark = false;
    Integer comparisons = 0;
    Integer profiles = 0;
    Integer zeros = 0;
    Integer negative_fixed_marks = 0;
    Integer negative_switched_marks = 0;
    bool exhaustive = true;
    bool distinct_only = false;
    bool mark_split = false;

    void check(const Profile& profile, int lower, int upper, std::vector<Minimum>& minima,
               std::vector<Minimum>& concentrated, std::vector<Minimum>& saturated) {
        const auto values = evaluate(profile, upper, !distinct_only);
        Row with_switched_mark{};
        if (mark_split) {
            with_switched_mark = evaluate(profile, upper, false, true)[4];
        }
        const int extra = std::accumulate(profile.begin(), profile.end(),
                                          -static_cast<int>(profile.size()));
        const int longest_run = *std::max_element(profile.begin(), profile.end());
        const int long_runs = static_cast<int>(std::count_if(profile.begin(), profile.end(),
                                                            [](int length) { return length > 1; }));
        bool previously_fell = false;
        ++profiles;
        for (int radius = lower; radius <= upper; ++radius) {
            const Integer total = slope(values, radius);
            const Integer tested = distinct_only ? values[4][radius] : total;
            ++comparisons;
            zeros += tested == 0;
            minima[radius].update(tested, profile);
            if (distinct_only) {
                if (values[4][radius] < 0) {
                    report("NEGATIVE four-distinct-runs contribution", profile, radius, total);
                    std::cout << "components 0,2,4 = " << values[0][radius] << ','
                              << values[2][radius] << ',' << values[4][radius] << '\n';
                    std::exit(1);
                }
                if (mark_split) {
                    const Integer switched = with_switched_mark[radius];
                    const Integer fixed = tested - switched;
                    negative_fixed_marks += fixed < 0;
                    negative_switched_marks += switched < 0;
                    if ((!negative_with_switched_mark && switched < 0) ||
                        (!negative_with_fixed_mark && fixed < 0)) {
                        negative_with_switched_mark |= switched < 0;
                        negative_with_fixed_mark |= fixed < 0;
                        report("negative switched/fixed mark component", profile, radius, tested);
                        std::cout << "pure switched, fixed = " << switched << ',' << fixed << '\n';
                    }
                }
                continue;
            }
            if (total < 0) {
                std::cout << "NEGATIVE slope " << total << " at d=" << radius << " for ";
                print_profile(profile);
                std::cout << '\n';
                std::exit(1);
            }
            if (long_runs == (extra + radius - 2) / (radius - 1)) {
                concentrated[radius].update(total, profile);
            }
            if (longest_run == std::min(radius, extra + 1)) {
                saturated[radius].update(total, profile);
            }
            if (!negative_jump_four && values[4][radius] < 0) {
                negative_jump_four = true;
                report("negative four-change component", profile, radius, total);
                std::cout << "components 0,2,4 = " << values[0][radius] << ','
                          << values[2][radius] << ',' << values[4][radius] << '\n';
            }
            if (!decreasing_radius && radius > lower && slope(values, radius - 1) > total) {
                decreasing_radius = true;
                report("slope falls as radius grows", profile, radius, total);
                std::cout << "previous radius slope=" << slope(values, radius - 1) << '\n';
            }
            if (radius > lower) {
                const Integer previous = slope(values, radius - 1);
                previously_fell |= previous > total;
                if (!not_unimodal && previously_fell && previous < total) {
                    not_unimodal = true;
                    report("nonunimodal radius dependence", profile, radius, total);
                    std::cout << "capped proper sequence";
                    for (int r = lower; r <= upper; ++r) {
                        std::cout << ' ' << r << ':' << slope(values, r);
                    }
                    std::cout << '\n';
                }
            }
            if (!concentrating_increases && exhaustive) {
                compare_concentration(profile, radius, total);
            }
        }
    }

    void compare_concentration(const Profile& profile, int radius, Integer total) {
        for (std::size_t a = 1; a < profile.size(); ++a) {
            for (std::size_t b = 1 + (a + 1) % 2; b < profile.size(); b += 2) {
                if (a == b || profile[a] < profile[b] || profile[b] < 2 || profile[a] == radius) {
                    continue;
                }
                Profile moved = profile;
                ++moved[a];
                --moved[b];
                const Integer concentrated_slope = slope(evaluate(moved, radius), radius);
                if (concentrated_slope > total) {
                    concentrating_increases = true;
                    report("same-color concentration increases slope", profile, radius, total);
                    std::cout << "concentrated profile ";
                    print_profile(moved);
                    std::cout << " has slope=" << concentrated_slope << '\n';
                    return;
                }
            }
        }
    }

    void enumerate(Profile& profile, int index, int remaining, int bound, std::vector<Minimum>& minima,
                   std::vector<Minimum>& concentrated, std::vector<Minimum>& saturated) {
        const int left = static_cast<int>(profile.size()) - index;
        if (left == 0) {
            // The total is reflection-invariant. A separated marked term
            // need not be, so the two-part scan keeps both orientations.
            if (!mark_split && std::lexicographical_compare(profile.rbegin(), profile.rend() - 1,
                                                            profile.begin() + 1, profile.end())) {
                return;
            }
            const int lower = std::max(static_cast<int>(profile.size()) / 2 + 1,
                                       *std::max_element(profile.begin(), profile.end()));
            if (lower <= bound) {
                check(profile, lower, bound, minima, concentrated, saturated);
            }
            return;
        }
        const int lo = std::max(1, remaining - (left - 1) * bound);
        const int hi = std::min(bound, remaining - (left - 1));
        for (int length = lo; length <= hi; ++length) {
            profile[index] = length;
            enumerate(profile, index + 1, remaining - length, bound, minima, concentrated, saturated);
        }
    }

    void report_minima(int length, int runs, int bound, const std::vector<Minimum>& minima,
                       const std::vector<Minimum>& concentrated, const std::vector<Minimum>& saturated) {
        for (int radius = runs / 2 + 1; radius <= bound; ++radius) {
            if (minima[radius].profile.empty()) {
                continue;
            }
            if (!minimum_not_concentrated && !concentrated[radius].profile.empty() &&
                concentrated[radius].value > minima[radius].value) {
                minimum_not_concentrated = true;
                report("no maximally concentrated minimizing profile", minima[radius].profile,
                       radius, minima[radius].value);
                std::cout << "least slope among maximally concentrated profiles="
                          << concentrated[radius].value << " at ";
                print_profile(concentrated[radius].profile);
                std::cout << '\n';
            }
            if (!minimum_not_saturated && !saturated[radius].profile.empty() &&
                saturated[radius].value > minima[radius].value) {
                minimum_not_saturated = true;
                report("no maximally long run in any minimizing profile", minima[radius].profile,
                       radius, minima[radius].value);
                std::cout << "least slope with a run as long as possible="
                          << saturated[radius].value << " at ";
                print_profile(saturated[radius].profile);
                std::cout << '\n';
            }
            std::cout << "min n=" << length << " m=" << runs << " d=" << radius
                      << " slope=" << minima[radius].value << " profile=";
            print_profile(minima[radius].profile);
            std::cout << '\n';
        }
    }

    static void report(const char* label, const Profile& profile, int radius, Integer total) {
        std::cout << label << " at d=" << radius << " for ";
        print_profile(profile);
        std::cout << ", total slope=" << total << '\n';
    }
};

int sample(int trials, bool distinct_only, bool mark_split) {
    std::mt19937 random(491521);
    auto draw = [&](int lo, int hi) { return std::uniform_int_distribution<int>(lo, hi)(random); };
    Search search;
    search.exhaustive = false;
    search.distinct_only = distinct_only;
    search.mark_split = mark_split;
    std::vector<Minimum> minima(max_radius + 1), concentrated(max_radius + 1), saturated(max_radius + 1);
    for (int trial = 0; trial < trials; ++trial) {
        const int radius = draw(5, 80);
        const int runs = 2 * draw(4, std::min(25, radius - 1));
        const int upper = std::min(2 * max_radius, 1 + (runs - 1) * radius);
        const int length = draw(2 * radius + 1, trial % 3 ? std::min(2 * radius + 10, upper) : upper);
        int extra = length - runs;
        const int active_lower = (extra + radius - 2) / (radius - 1);
        const int active_upper = std::min(runs - 1, extra);
        const int active = draw(active_lower, trial % 2 ? std::min(active_lower + 3, active_upper) : active_upper);
        Profile profile(runs, 1);
        std::vector<int> positions(runs - 1);
        std::iota(positions.begin(), positions.end(), 1);
        std::shuffle(positions.begin(), positions.end(), random);
        for (int index = 0; index < active; ++index) {
            const int left = active - index - 1;
            const int allocate = draw(std::max(1, extra - left * (radius - 1)),
                                      std::min(radius - 1, extra - left));
            profile[positions[index]] += allocate;
            extra -= allocate;
        }
        const int lower = std::max(runs / 2 + 1, *std::max_element(profile.begin(), profile.end()));
        search.check(profile, lower, (length - 1) / 2, minima, concentrated, saturated);
    }
    const auto minimum = std::min_element(minima.begin(), minima.end(), [](const Minimum& a, const Minimum& b) {
        return a.value < b.value;
    });
    Search::report("minimum in sample", minimum->profile, static_cast<int>(minimum - minima.begin()), minimum->value);
    std::cout << search.profiles << " sampled profiles, " << search.comparisons
              << " eligible profile/radius comparisons, " << search.zeros << " zero\n";
    if (mark_split) {
        std::cout << "negative switched mark=" << search.negative_switched_marks
                  << " negative fixed mark=" << search.negative_fixed_marks << '\n';
    }
    return 0;
}

int eight_run_deficit_three() {
    constexpr int runs = 8;
    constexpr int deficit = 3;
    constexpr int length_classes = 1 << (2 * (runs - 2));
    for (int shortfall = 0; shortfall < deficit; ++shortfall) {
        Minimum minimum;
        int checked = 0;
        for (int chosen = 1; chosen < runs; ++chosen) {
            for (int code = 0; code < length_classes; ++code) {
                Profile profile(runs, 1);
                int remaining_digits = code;
                int outside_length = 1;
                for (int run = 1; run < runs; ++run) {
                    if (run != chosen) {
                        profile[run] = remaining_digits % 4 + 1;
                        remaining_digits /= 4;
                        outside_length += profile[run];
                    }
                }
                const int radius = outside_length - deficit;
                if (radius <= runs / 2) {
                    continue;
                }
                profile[chosen] = radius - shortfall;
                const Integer tested = evaluate(profile, radius, false)[4][radius];
                minimum.update(tested, profile);
                ++checked;
            }
        }
        std::cout << "shortfall " << shortfall << ": " << checked << " classes, minimum "
                  << minimum.value << ", profile ";
        print_profile(minimum.profile);
        std::cout << '\n';
        if (minimum.value <= 0) {
            return 1;
        }
    }
    return 0;
}

int main(int argc, char* argv[]) {
    if (argc == 2 && std::string(argv[1]) == "--eight-run-deficit-three") {
        return eight_run_deficit_three();
    }
    if (argc == 4 && (std::string(argv[1]) == "--exhaustive" || std::string(argv[1]) == "--distinct" ||
                      std::string(argv[1]) == "--parts")) {
        const int first = std::atoi(argv[2]);
        const int last = std::atoi(argv[3]);
        if (first < 11 || last < first || last > 29) {
            return 2;
        }
        Search search;
        search.distinct_only = std::string(argv[1]) != "--exhaustive";
        search.mark_split = std::string(argv[1]) == "--parts";
        for (int length = first; length <= last; ++length) {
            const int bound = (length - 1) / 2;
            for (int runs = 8; runs < 2 * bound; runs += 2) {
                Profile profile(runs, 1);
                std::vector<Minimum> minima(bound + 1);
                std::vector<Minimum> concentrated(bound + 1);
                std::vector<Minimum> saturated(bound + 1);
                search.enumerate(profile, 1, length - 1, bound, minima, concentrated, saturated);
                search.report_minima(length, runs, bound, minima, concentrated, saturated);
            }
            std::cout << "through length " << length << ": " << search.profiles
                      << (search.mark_split ? " marked profiles, " : " reflection orbits, ") << search.comparisons
                      << " eligible profile/radius comparisons, " << search.zeros << " zero\n";
        }
        if (search.mark_split) {
            std::cout << "negative switched mark=" << search.negative_switched_marks
                      << " negative fixed mark=" << search.negative_fixed_marks << '\n';
        }
        return 0;
    }
    if (argc == 3 && (std::string(argv[1]) == "--sample" || std::string(argv[1]) == "--sample-distinct" ||
                      std::string(argv[1]) == "--sample-parts") &&
        std::atoi(argv[2]) > 0) {
        return sample(std::atoi(argv[2]), std::string(argv[1]) != "--sample",
                      std::string(argv[1]) == "--sample-parts");
    }
    if (argc >= 10 && (std::string(argv[1]) == "--profile" || std::string(argv[1]) == "--profile-distinct")) {
        const int radius = std::atoi(argv[2]);
        Profile profile;
        for (int index = 3; index < argc; ++index) {
            profile.push_back(std::atoi(argv[index]));
        }
        if (profile.size() % 2 || profile.front() != 1 || radius < 0 || radius > max_radius ||
            *std::min_element(profile.begin(), profile.end()) < 1) {
            return 2;
        }
        const auto values = evaluate(profile, radius, std::string(argv[1]) != "--profile-distinct");
        std::cout << "slope=" << slope(values, radius) << " jumps 0,2,4 = " << values[0][radius]
                  << ',' << values[2][radius] << ',' << values[4][radius] << '\n';
        return 0;
    }
    std::cerr << "usage: (--exhaustive|--distinct|--parts) FIRST_LENGTH LAST_LENGTH, "
              << "(--profile|--profile-distinct) RADIUS LENGTHS..., "
              << "(--sample|--sample-distinct|--sample-parts) TRIALS, or --eight-run-deficit-three\n";
    return 2;
}
