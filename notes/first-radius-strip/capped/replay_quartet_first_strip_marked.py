#!/usr/bin/env python3
"""Replay the first-strip marked-switch support argument by listing quartets."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

from check_quartet_obstructions import interval_weights


def parts(profile, order, radius, alternating):
    total = 0
    independent_mark = Counter()
    local_mark = Counter()
    shell = Counter()
    m = len(profile)
    for selected in combinations(order, 4):
        offsets, cumulative = interval_weights(tuple(sorted(profile[i] for i in selected if i)))
        switched = set(selected)
        for initial in (0, 1):
            state = initial
            distance = 0
            support = {0}
            for i in order:
                if i in switched:
                    state = 1 - state
                    distance += int(state != i % 2) + int(i == 0)
                elif state != i % 2:
                    distance += profile[i]
                    support.add(i)
                elif i == 0:
                    break
            else:
                remaining = radius - distance
                if remaining < 0:
                    continue
                if 0 in switched:
                    count = cumulative[min(remaining, len(cumulative) - 1)]
                    total += count
                    if alternating:
                        assert len(support) == m // 2 - 1
                        ff = [i for i in support if (i + 1) % m in support]
                        if not ff:
                            independent_mark[frozenset(support)] += count
                        else:
                            assert ff in ([m - 1], [0])
                            neighbor = 1 if ff == [0] else m - 1
                            local_mark[frozenset(support - {neighbor}), neighbor] += count
                elif remaining < len(offsets):
                    count = offsets[remaining]
                    total -= count
                    if alternating:
                        assert len(support) == m // 2 - 2
                        assert all((i + 1) % m not in support for i in support)
                        shell[frozenset(support)] += count
    return total, independent_mark, local_mark, shell


def gap_data(support, m):
    ordered = sorted(support) + [m]
    gaps = [j - i for i, j in zip(ordered, ordered[1:])]
    assert min(gaps) >= 2
    return gaps[0] > 2, gaps[-1] > 2, sum(g > 2 for g in gaps)


def replay(profile):
    m = len(profile)
    p = m // 2
    x = p - 4
    radius = p + 1
    assert 2 * radius < sum(profile) and max(profile) <= radius and profile[0] == 1

    original_order = tuple(range(m))
    sorted_order = original_order[::2] + original_order[1::2]
    sorted_value, _, _, _ = parts(profile, sorted_order, radius, False)
    assert sorted_value >= p * (2*p*p + 1) // 3 - 2*p - comb(p-1, 2)

    value, isolated_mark, marked, shells = parts(profile, original_order, radius, True)
    assert all(count <= 20 for count in isolated_mark.values())
    assert value == sum(isolated_mark.values()) + sum(marked.values()) - sum(shells.values())
    allowance = 0
    slide_count = 0
    donors = set()
    for support in {sites for sites, _ in marked}:
        right, left, longs = gap_data(support, m)
        right_count, left_count = marked[support, 1], marked[support, m-1]
        assert right or not right_count
        assert left or not left_count
        if right and left:
            debt = right_count + left_count - shells[support]
            assert debt <= 18
            allowance += max(debt, 0)
        else:
            debt = right_count + left_count - shells[support]
            if longs <= 3:
                assert debt <= 7
                allowance += max(debt, 0)
            elif debt > 0:
                assert right and not left and debt <= 3
                assert all(profile[i] == 1 for i in support | {2})
                donor = frozenset((support - {3}) | {2})
                assert donor not in donors and gap_data(donor, m)[:2] == (False, False)
                assert shells[donor] >= debt
                donors.add(donor)
                slide_count += 1
    paid = 0
    independent_bound = 20*comb(p, 2) if p < 16 else 20*(3*p - 5)
    for support, count in isolated_mark.items():
        right, left, longs = gap_data(support, m)
        if p < 16 or right or left or longs != 2 or not count:
            allowance += count
            continue
        ordered = sorted(support)
        excluded = {ordered[1], ordered[-1], ordered[2]}
        for i, j in zip(ordered, ordered[1:] + [m]):
            if j-i == 3:
                excluded.update((i, j % m))
        deletable = support - excluded - {0}
        assert len(deletable) >= p-9
        for site in deletable:
            destination = support - {site}
            assert destination not in donors and gap_data(destination, m) == (False, False, 3)
            assert Fraction(count, len(deletable)) <= shells[destination]
            donors.add(destination)
            paid += 1
    assert value <= allowance
    assert allowance <= independent_bound + 14*(1 + 3*x + 3*comb(x, 2)) + 18*(3 + 3*x + comb(x, 2))
    return slide_count, paid


def sample_profiles():
    for profile in product(range(1, 5), repeat=3):
        left, right, outside = profile
        yield (1, right, 1, 1, 1, outside, 1, left)
    random = Random(1941)
    for half_runs in range(4, 11):
        for _ in range(22):
            modes = [random.randint(1, half_runs + 1) for _ in range(2*half_runs - 1)]
            units = random.randint(0, len(modes))
            for i in random.sample(range(len(modes)), units):
                modes[i] = 1
            yield (1, *modes)
        if half_runs >= 6:
            # Build four long gaps, with the marked right gap the only marked long gap.
            gaps = (3, 3, 3, 3) + (2,) * (half_runs - 6)
            sites = {0}
            i = 0
            for gap in gaps[:-1]:
                i += gap
                sites.add(i)
            for j in set(range(4, 2*half_runs)) - sites:
                lengths = [1] * (2*half_runs)
                lengths[j] = half_runs + 1
                yield tuple(lengths)


    for half_runs in (16, 17):
        for changes in ((3, 7), (1, 2), (4, 10), (half_runs-4, half_runs-3)):
            gaps = [2] * (half_runs-1)
            for index in changes:
                gaps[index] = 3
            sites = {0}
            i = 0
            for gap in gaps[:-1]:
                i += gap
                sites.add(i)
            lengths = [1] * (2*half_runs)
            for j in random.sample(sorted(set(range(1, 2*half_runs))-sites), 5):
                lengths[j] = 3
            yield tuple(lengths)


def main():
    profiles = slides = independent = 0
    for profile in sample_profiles():
        if sum(profile) <= len(profile) + 2:
            continue
        profiles += 1
        moved, paid = replay(profile)
        slides += moved
        independent += paid
    assert slides > 0 and independent > 0
    print(f"{profiles} exact profile replays; {slides} right deficits and {independent} independent support charges assigned to distinct shells.")


if __name__ == "__main__":
    main()
