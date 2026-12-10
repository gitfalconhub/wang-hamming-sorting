#!/usr/bin/env python3
"""Replay the shortest-peer polynomial through its first nonempty layer."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

from check_quartet_obstructions import grouped_quartets


def normalized_trace(order, selected):
    """Remove one factor 1-q per diagonal, and absorb the selected signs."""
    trace = Counter()
    for start in (0, 1):
        states = Counter({(start, 0, 0): 1})
        for index in order:
            bit = index % 2
            flipped = index == 0 or index in selected
            effective = bit ^ flipped
            mark = int(index == 0)
            updated = Counter()
            for (phase, changes, weight), count in states.items():
                if phase == effective:
                    updated[phase, changes, weight + mark] += -count if mark else count
                if changes < 4:
                    arrival = 1 - phase
                    exponent = weight + mark + int(arrival != bit)
                    updated[arrival, changes + 1, exponent] += (
                        -count if index in selected else count
                    )
            states = updated
        for (phase, changes, weight), count in states.items():
            if phase == start and changes == 4:
                trace[weight] += count
    return {weight: count for weight, count in trace.items() if count}


def boundary_choices(m, selected):
    effective = [(index % 2) ^ (index == 0 or index in selected) for index in range(m)]
    boundaries = [index for index in range(m) if effective[index - 1] != effective[index]]
    if len(boundaries) != 4:
        return Counter()
    counts = Counter()
    for preceding in product((0, 1), repeat=4):
        sites = {(index - prior) % m for index, prior in zip(boundaries, preceding)}
        if len(sites) == 4:
            counts[sum(preceding)] += 1
    return counts


def check_polynomials():
    profiles = {}
    count = 0
    for m in range(8, 17, 2):
        first = m // 2 - 3
        sorted_order = list(range(0, m, 2)) + list(range(1, m, 2))
        polynomials = []
        for size in range(first + 1):
            for subset in combinations(range(1, m), size):
                selected = set(subset)
                count += 1
                actual_sorted = normalized_trace(sorted_order, selected)
                actual_alt = normalized_trace(range(m), selected)
                sorted_expected = {2: 1, 3: 2, 4: 1} if not size else {}
                alt_expected = {}
                if size == first:
                    choices = boundary_choices(m, selected)
                    if choices:
                        assert choices[2] >= 1
                    alt_expected = {1 + power: -count for power, count in choices.items()}
                    if all(index % 2 == 0 for index in subset):
                        sorted_expected = {3: -1}
                assert actual_sorted == sorted_expected, (m, subset, actual_sorted)
                assert actual_alt == alt_expected, (m, subset, actual_alt)
                difference = Counter(actual_sorted)
                difference.subtract(actual_alt)
                assert all(coefficient >= 0 for coefficient in difference.values())
                if any(difference.values()):
                    polynomials.append((subset, difference))
        profiles[m] = polynomials
    print(f"Matched sorted and alternating exact polynomials at {count:,} subsets.")
    return profiles


def coefficient(polynomial, radius):
    return sum(count * comb(radius - power + 3, 3)
               for power, count in polynomial.items() if power <= radius)


def check_profiles(polynomials):
    rng = Random(491521)
    lower_bounds = equalities = 0
    for m in (8, 10, 12, 14):
        p = m // 2
        for _ in range(45):
            lengths = (1, *(rng.randint(3, 9) for _ in range(m - 1)))
            ascending = sorted(lengths[1:])
            floor = max(p + 1, max(lengths))
            upper = min(sum(ascending[:p-2]), (sum(lengths) - 1) // 2)
            if floor > upper:
                continue
            radius = rng.randint(floor, upper)
            actual = sum(grouped_quartets(lengths, radius).values())
            expected = sum(coefficient(poly, radius - sum(lengths[i] for i in subset))
                           for subset, poly in polynomials[m])
            assert actual == expected, (m, lengths, radius, actual, expected)
            baseline = (radius - 1) * (2 * (radius - 1)**2 + 1) // 3
            if radius <= sum(ascending[:p-3]):
                assert actual == baseline
                equalities += 1
            else:
                assert actual >= baseline
                lower_bounds += 1
    print(f"Literal quartets matched {equalities:,} exact-profile values "
          f"and {lower_bounds:,} first-layer values.")


def check_second_layer():
    checked = 0
    layers = {}
    for m in range(8, 17, 2):
        layer = []
        p = m // 2
        sorted_order = list(range(0, m, 2)) + list(range(1, m, 2))
        for subset in combinations(range(1, m), p-2):
            selected = set(subset)
            flips = selected | {0}
            adjacent = sum((index+1) % m in flips for index in flips)
            sorted_trace = normalized_trace(sorted_order, selected)
            alternating = normalized_trace(range(m), selected)
            trace = Counter(sorted_trace)
            trace.subtract(alternating)
            effective = [(index % 2) ^ (index in flips) for index in range(m)]
            singleton_runs = sum(effective[index-1] != effective[index] != effective[(index+1) % m]
                                 for index in range(m))
            if not adjacent:
                color_zero = all(index % 2 == 0 for index in subset)
                h = 2 - singleton_runs
                wanted = (-(p-1),) * 2 + (0, -(p-1), -(p-1)) if color_zero else (
                    -(p-1), -h*(p-2), -2*(p-1-h), -h*(p-2), -(p-1)
                )
            elif adjacent == 1:
                wanted = (-1, -(4-singleton_runs), -(6-2*singleton_runs),
                          -(4-singleton_runs), -1)
            else:
                wanted = (0,) * 5
            assert tuple(trace[q] for q in range(1, 6)) == wanted, (m, subset, trace, wanted)
            assert all(value <= 0 for value in trace.values()), (m, subset, trace)
            if adjacent == 0:
                deletions = subset
            elif adjacent == 1:
                pair = next((i, (i+1) % m) for i in flips if (i+1) % m in flips)
                deletions = tuple(i for i in pair if i)
            if adjacent <= 1:
                layer.append((subset, trace, deletions, adjacent))
            checked += 1
        layers[m] = layer
    print(f"Matched all second-layer coefficients at {checked:,} subsets.")
    return layers


def check_charges(first_layers, second_layers):
    rng = Random(491521)
    checked = redirected = literal = 0
    used_radii = Counter()
    for m, layer in second_layers.items():
        p = m // 2
        first = dict(first_layers[m])
        if m == 8:
            length_choices = product(range(1, 5), repeat=m-1)
        else:
            length_choices = (tuple(rng.randint(1, 6) for _ in range(m-1)) for _ in range(300))
        for peers in length_choices:
            lengths = (1, *peers)
            shortest = sum(sorted(peers)[:p-2])
            for radius in (shortest+1, shortest+2):
                if not p < radius < (sum(lengths)+1)//2 or max(lengths) > radius:
                    continue
                charges = Counter()
                for subset, trace, deletions, adjacent in layer:
                    r = radius - sum(lengths[i] for i in subset)
                    if r < 1:
                        continue
                    assert r <= 2
                    loss = -coefficient(trace, r)
                    allocation = {i: Fraction(loss, len(deletions)) for i in deletions}
                    destinations = {i: tuple(j for j in subset if i != j) for i in deletions}
                    if adjacent == 0 and r == 1:
                        nonunit = next(i for i in deletions if lengths[i] > 1)
                        allocation = {i: 1 + int(i == nonunit) for i in deletions}
                    if adjacent == 0 and r == 2 and p == 4 and any(i % 2 for i in subset):
                        for i in deletions:
                            if lengths[i] + r == 4 and first[destinations[i]][2] == 1:
                                other = next(j for j in deletions if i != j)
                                assert first[destinations[other]][2] >= 2
                                allocation[i] -= 1
                                allocation[other] += 1
                                redirected += 1
                                break
                    assert sum(allocation.values()) == loss
                    for i, charge in allocation.items():
                        charges[destinations[i]] += charge
                for subset, charge in charges.items():
                    residual = radius - sum(lengths[i] for i in subset)
                    capacity = coefficient(first[subset], residual)
                    assert charge <= capacity, (lengths, radius, subset, charge, capacity)
                    used_radii[min(residual, 5)] += 1
                if checked % 211 == 0 and m <= 14:
                    ground = sum(grouped_quartets(lengths, radius).values())
                    first_total = sum(coefficient(poly, radius - sum(lengths[i] for i in subset))
                                      for subset, poly in first.items())
                    assert ground == first_total - sum(charges.values())
                    literal += 1
                checked += 1
    assert redirected > 0
    assert set(used_radii) == {2, 3, 4, 5}
    print(f"All charges fit on {checked:,} profiles, including {redirected:,} eight-run redirects "
          f"and {literal:,} literal signed sums. Destination radii: {dict(sorted(used_radii.items()))}.")


if __name__ == "__main__":
    first = check_polynomials()
    check_profiles(first)
    check_charges(first, check_second_layer())
