#!/usr/bin/env python3
"""Independent exact replays by listing four switch runs directly."""

from collections import Counter
from functools import cache
from itertools import accumulate, combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from check_neutral_cubics import coefficients, cubic
from check_neutral_growth import neutral_gap


@cache
def interval_weights(lengths):
    row = [1]
    for length in lengths:
        extended = [0] * (len(row) + length - 1)
        for degree, value in enumerate(row):
            for offset in range(length):
                extended[degree + offset] += value
        row = extended
    return row, list(accumulate(row))


def quartet_in_order(profile, radius, order, selected):
    marked_switches = 0 in selected
    exact, cumulative = interval_weights(tuple(sorted(profile[i] for i in selected if i)))
    total = 0
    for initial in (0, 1):
        previous = initial
        shift = 0
        for run in order:
            color = 1 - run % 2
            if run in selected:
                previous = 1 - previous
                shift += previous != color
                shift += run == 0
            elif run == 0:
                if previous == color:
                    break
                shift += 1
            elif previous != color:
                shift += profile[run]
        else:
            index = radius - shift
            if marked_switches and index >= 0:
                total += cumulative[min(index, len(cumulative) - 1)]
            elif not marked_switches and 0 <= index < len(exact):
                total -= exact[index]
    return total


def grouped_quartets(profile, radius):
    original = list(range(len(profile)))
    sorted_order = original[::2] + original[1::2]
    groups = Counter()
    for selected in combinations(original, 4):
        key = (0 in selected, sum(i % 2 == 0 for i in selected))
        groups[key] += quartet_in_order(profile, radius, sorted_order, selected)
        groups[key] -= quartet_in_order(profile, radius, original, selected)
    return groups


def slope(profile, radius):
    grown = (2,) + profile[1:]
    answer = neutral_gap(grown)[radius] - neutral_gap(profile)[radius]
    assert answer == cubic(coefficients(len(profile)), profile[1:], radius)
    return answer


def profiles(n, m, d):
    for cuts in combinations(range(2, n), m - 2):
        ends = (0, 1) + cuts + (n,)
        lengths = tuple(b - a for a, b in zip(ends, ends[1:]))
        if max(lengths) <= d:
            yield lengths


def check_extrema():
    # At (n,m,d)=(17,8,8), the fewest possible nonsingletons is two.
    n, m, d = 17, 8, 8
    concentrated = (profile for profile in profiles(n, m, d) if sum(x > 1 for x in profile) == 2)
    values = coefficients(m)
    scores = [cubic(values, profile[1:], d) for profile in concentrated]
    assert len(scores) == 126 and min(scores) == 9
    assert slope((1, 1, 1, 1, 8, 1, 2, 2), d) == 8

    # An extremizer need not even have one run as long as the radius.
    n, m, d = 18, 10, 6
    saturated = (profile for profile in profiles(n, m, d) if max(profile) == d)
    values = coefficients(m)
    scores = [cubic(values, profile[1:], d) for profile in saturated]
    assert min(scores) == 126
    assert slope((1, 1, 1, 5, 1, 1, 1, 5, 1, 1), d) == 123
    print(f"Maximum-length obstruction replayed on all {len(scores):,} profiles with a run of length {d}.")


def main():
    fixed = grouped_quartets((1, 1, 1, 1, 1, 3, 2, 1), 5)
    assert sum(value for (switched, _), value in fixed.items() if switched) == 13
    assert sum(value for (switched, _), value in fixed.items() if not switched) == -3
    assert sum(fixed.values()) == 10

    color = grouped_quartets((1, 1, 1, 3, 1, 1, 1, 3), 5)
    assert color[True, 2] == -5
    assert color[False, 2] == -2
    assert sum(color.values()) == 15

    assert slope((1, 1, 1, 3, 1, 3, 3, 2), 5) == 120
    assert slope((1, 1, 1, 2, 1, 4, 3, 2), 5) == 121
    assert [slope((1, 1, 1, 1, 1, 6, 1, 1, 6, 1), r) for r in (6, 7, 8, 9)] == [132, 131, 135, 124]
    check_extrema()
    print("Marked quartet, color group, concentration, and radius witnesses all replayed exactly.")


if __name__ == "__main__":
    main()
