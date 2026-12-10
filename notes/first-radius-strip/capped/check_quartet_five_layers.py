#!/usr/bin/env python3
"""Replay the five signed subset layers and the first-radius charge."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
from runpy import run_path

from check_quartet_obstructions import grouped_quartets


transfer = run_path(str(Path(__file__).with_name("quartet-adversary-replay.py")))
normalized_trace = transfer["normalized_trace"]


def leading_coefficient(p, flipped_count, adjacent):
    extra_pairs = 2 - p + flipped_count - adjacent
    available = flipped_count - adjacent
    if not 0 <= extra_pairs <= available:
        return 0
    sign = -1 if (flipped_count - p + 2) % 2 else 1
    return sign * comb(available, extra_pairs)


def expected_sorted(p, selected):
    size = len(selected)
    opposite = sum(i % 2 for i in selected)
    if size == p - 1 and opposite == 0:
        return {2: 2*p - 4, 3: 2*(2*p - 4) - p*(2*p - 3), 4: 2*p - 4}
    if size == p - 1 and opposite in (1, p - 1):
        return {3: -1}
    if size == p and opposite in (1, p):
        return {2: -1, 3: 2*p - 4, 4: -1}
    if size == p + 1 and opposite in (2, p):
        return {3: -1}
    return {}


def check(m):
    p = m // 2
    original = range(m)
    sorted_order = list(range(0, m, 2)) + list(range(1, m, 2))
    credit, charges = {}, Counter()
    count = 0

    for size in range(2*p):
        for positions in combinations(range(1, m), size):
            subset = frozenset(positions)
            flipped = subset | {0}

            def neighbors(i):
                return int((i-1) % m in flipped) + int((i+1) % m in flipped)

            adjacent = sum((i+1) % m in flipped for i in flipped)
            sorted_trace = normalized_trace(sorted_order, subset)
            alternating = normalized_trace(original, subset)
            numerator = Counter(sorted_trace)
            numerator.subtract(alternating)
            assert all(numerator[j] == numerator[6-j] for j in range(1, 6))
            assert numerator[3] == 2 * (numerator[2] - numerator[1])
            assert numerator[1] == leading_coefficient(p, len(flipped), adjacent)
            if size < p - 3 or size > p + 1:
                assert not alternating
                if size not in (0, 2*p - 2, 2*p - 1):
                    assert not sorted_trace
            if p - 1 <= size <= p + 1:
                assert sorted_trace == expected_sorted(p, subset), (m, subset, sorted_trace)
            if size in (p - 3, p - 1, p + 1):
                if size == p - 1 and adjacent == 0:
                    a, b = comb(p, 2), 2*p - 4
                    assert [numerator[i] for i in range(1, 6)] == [a, b, 2*b - 2*a, b, a]
                else:
                    assert min(numerator.values(), default=0) >= 0
            if size in (p - 2, p):
                assert max(numerator.values(), default=0) <= 0

            if size == p - 1:
                credit[subset] = 4*numerator[1] + numerator[2]
            if size == p and numerator[1] < 0:
                if adjacent == 2:
                    deletable = list(subset)
                else:
                    assert adjacent == 3
                    deletable = [i for i in subset if neighbors(i) > 0]
                    assert len(deletable) >= 3
                for i in deletable:
                    charges[subset - {i}] += Fraction(-numerator[1], len(deletable))
            count += 1

    for subset, charge in charges.items():
        assert charge <= credit[subset], (m, subset, charge, credit[subset])
    return count, len(charges)


def check_lowering_obstruction():
    profile = (1, 1, 2, 2, 2, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1)
    radius = 11
    direct = lambda lengths: sum(grouped_quartets(lengths, radius).values())
    shorter = [direct(profile[:i] + (1,) + profile[i+1:])
               for i, length in enumerate(profile) if length == 2]
    assert direct(profile) == 1371
    assert shorter == [1872, 1481, 1613, 1589, 1550, 1613, 1675]


if __name__ == "__main__":
    results = [check(m) for m in range(8, 17, 2)]
    print(f"Matched {sum(count for count, _ in results):,} subset polynomials and "
          f"{sum(destinations for _, destinations in results):,} charge destinations.")
    check_lowering_obstruction()
    print("Literal quartets matched the seven strict increases on shortening.")
