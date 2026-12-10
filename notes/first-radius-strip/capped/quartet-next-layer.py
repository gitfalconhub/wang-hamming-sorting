#!/usr/bin/env python3
"""Check total charge and the leading higher-layer coefficient."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from pathlib import Path
from random import Random
from runpy import run_path

from check_quartet_obstructions import grouped_quartets

old = run_path(str(Path(__file__).with_name("quartet-adversary-replay.py")))
coefficient = old["coefficient"]
normalized_trace = old["normalized_trace"]


def leading(m, subset):
    flipped = set(subset) | {0}
    edges = sum((i + 1) % m in flipped for i in flipped)
    f = len(flipped)
    half_changes = m // 2 - f + edges
    choose = 2 - half_changes
    if 0 <= choose <= f - edges:
        return (-1 if (f - m // 2) % 2 else 1) * comb(f - edges, choose)
    return 0


def check_leading():
    tested = 0
    for m in range(8, 17, 2):
        sorted_order = (*range(0, m, 2), *range(1, m, 2))
        for size in (m // 2 - 1, m // 2):
            for subset in combinations(range(1, m), size):
                a = normalized_trace(sorted_order, subset).get(1, 0)
                b = normalized_trace(range(m), subset).get(1, 0)
                assert a == 0 and a - b == leading(m, subset)
                tested += 1
    print(f"Verified {tested:,} exact leading coefficients in the two higher layers.")


def check_charges(first_layers, second_layers):
    rng = Random(491521)
    tested = translated = concrete = first_strip = 0
    extra_unit_cases = 0
    maximum = Fraction(0)
    for m, layer in second_layers.items():
        p = m // 2
        k = p - 2
        first = dict(first_layers[m])
        positive = []
        sorted_order = (*range(0, m, 2), *range(1, m, 2))
        for subset in combinations(range(1, m), k + 1):
            sorted_trace = normalized_trace(sorted_order, subset)
            alternating_trace = normalized_trace(range(m), subset)
            poly = {power: sorted_trace.get(power, 0) - alternating_trace.get(power, 0)
                    for power in (1, 2)}
            assert coefficient(poly, 1) >= 0 and coefficient(poly, 2) >= 0
            positive.append((subset, poly))
        if m == 8:
            profiles = product(range(1, 5), repeat=m-1)
        else:
            profiles = (
                tuple(rng.choices((1, 2, 3, 4, 8), (14, 7, 5, 2, 1), k=m-1))
                for _ in range(400)
            )
        for peers in profiles:
            lengths = (1, *peers)
            d = sum(sorted(peers)[:k]) + 3
            boundary = d == p + 1 and peers.count(1) == k
            extra_unit = d == p + 1 and peers.count(1) == k + 1
            if not ((p + 2 <= d or boundary or extra_unit) and 2 * d < sum(lengths) and max(lengths) <= d):
                continue
            extra_unit_cases += extra_unit
            first_strip += boundary
            charges = Counter()
            for subset, trace, deletions, edges in layer:
                r = d - sum(lengths[j] for j in subset)
                if r < 1:
                    continue
                assert r <= 3
                loss = -coefficient(trace, r)
                if r == 1 and edges == 0:
                    special = next(j for j in deletions if lengths[j] > 1)
                    split = {j: 1 + int(j == special) for j in deletions}
                else:
                    split = dict.fromkeys(deletions, Fraction(loss, len(deletions)))
                assert sum(split.values()) == loss
                for j, payment in split.items():
                    target = tuple(i for i in subset if i != j)
                    charges[target] += payment
            overflow = Fraction(0)
            for subset, payment in charges.items():
                r = d - sum(lengths[i] for i in subset)
                credit = coefficient(first[subset], r)
                delta = max(0, payment - credit)
                ell = first[subset][2]
                if extra_unit:
                    bound = (0, 33, 24, 17, 0)[ell] if r == 4 else (
                        (0, 15, 10, 4, 0)[ell] if r == 3 else 0
                    )
                elif ell == 1:
                    bound = 18 + Fraction(36, k) if r == 5 else 8 + Fraction(18, k)
                elif ell == 2:
                    bound = max(2 + Fraction(28, k), 5 + Fraction(16, k)) if r == 5 else 5
                else:
                    bound = 0
                assert delta <= bound, (lengths, subset, delta, bound)
                overflow += delta
            reserve = coefficient(first[()], d)
            if extra_unit:
                assert overflow <= 15 * k**2 + 69 * k - 24
            else:
                assert overflow <= reserve
                maximum = max(maximum, overflow / reserve)
            if m <= 14 and tested % 131 == 0:
                credited = sum(coefficient(poly, d - sum(lengths[i] for i in subset))
                               for subset, poly in first.items())
                third = sum(coefficient(poly, d - sum(lengths[i] for i in subset))
                            for subset, poly in positive)
                literal = sum(grouped_quartets(lengths, d).values())
                assert literal == credited + third - sum(charges.values())
                concrete += 1
                translated += third > 0
            tested += 1
    print(f"Audited {tested:,} profiles, including {first_strip:,} with exactly p−2 units in the first strip.")
    print(f"The new aggregate charge bound also fits {extra_unit_cases:,} profiles with one additional unit.")
    print(f"The audit used at most {maximum} of the empty term.")
    print(f"Matched {concrete:,} independent literal quartet sums, including {translated:,} with positive third layer.")


if __name__ == "__main__":
    check_leading()
    check_charges(old["check_polynomials"](), old["check_second_layer"]())
