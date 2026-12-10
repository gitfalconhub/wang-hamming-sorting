#!/usr/bin/env python3
"""Replay arbitrary-degree normalized traces and alternating gap counts."""

from collections import Counter
from itertools import combinations
from math import comb
from random import Random

from check_first_strip_gap_charges import compositions
from check_quartet_obstructions import interval_weights


def ordered_trace(order, selected, degree):
    answer = Counter()
    for start in (0, 1):
        table = Counter({(start, 0, 0): 1})
        for site in order:
            updated = Counter()
            bit = site % 2
            mark = int(site == 0)
            flipped = mark or site in selected
            pin = bit ^ flipped
            for (phase, changes, exponent), count in table.items():
                if phase == pin:
                    updated[phase, changes, exponent + mark] += -count if mark else count
                if changes < degree:
                    arrival = 1 - phase
                    power = exponent + mark + (arrival != bit)
                    updated[arrival, changes + 1, power] += -count if site in selected else count
            table = updated
        for (end, changes, power), count in table.items():
            if end == start and changes == degree:
                answer[power] += count
    return answer


def check_basis(p, s, selected):
    alternating = tuple(range(2*p))
    sorted_order = alternating[::2] + alternating[1::2]
    coefficients = ordered_trace(sorted_order, selected, 2*s)
    coefficients.subtract(ordered_trace(alternating, selected, 2*s))
    for j in range(s):
        leading = coefficients[j+1]
        power = 2*(s-1-j)
        for k in range(power+1):
            value = leading * (-1)**k * comb(power, k)
            for offset, factor in ((0, 1), (1, 2), (2, 1)):
                coefficients[j+1+k+offset] -= value * factor
    assert not any(coefficients.values()), (p, s, selected, coefficients)


def literal_alt(profile, radius, degree):
    answer = 0
    for switches in combinations(range(len(profile)), degree):
        offsets, cumulative = interval_weights(tuple(sorted(profile[i] for i in switches if i)))
        selected = set(switches)
        for start in (0, 1):
            bit = start
            distance = 0
            for i, length in enumerate(profile):
                if i in selected:
                    bit = 1-bit
                    distance += int(bit != i % 2) + int(i == 0)
                elif bit != i % 2:
                    distance += length
                elif i == 0:
                    break
            else:
                rem = radius - distance
                if rem >= 0:
                    if 0 in selected:
                        answer += cumulative[min(rem, len(cumulative)-1)]
                    elif rem < len(offsets):
                        answer -= offsets[rem]
    return answer


def gap_alt(profile, radius, degree):
    p, s = len(profile)//2, degree//2
    answer = 0
    for shell, extra in ((True, 2*s), (False, 2*s-2)):
        for slacks in compositions(extra, p-extra//2):
            support = [0]
            for a in slacks[:-1]:
                support.append(support[-1]+2+a)
            residual = radius-sum(profile[i] for i in support)
            if residual < 0:
                continue

            def offsets(length):
                return [int(i < length) for i in range(residual+1)]

            def mul(first, second):
                return [sum(first[j]*second[i-j] for j in range(i+1))
                        for i in range(residual+1)]

            def polynomial_product(polys):
                out = [1] + [0]*residual
                for poly in polys:
                    out = mul(out, poly)
                return out

            def shift(poly, by):
                return [0]*min(by, residual+1)+poly[:max(0,residual+1-by)]

            def gap(site_lengths):
                polys = (shift(polynomial_product(map(offsets, site_lengths[:i]+site_lengths[i+1:])), i)
                         for i in range(len(site_lengths)))
                return list(map(sum, zip(*polys)))

            sites = [profile[pos+1:pos+slack+2] for pos, slack in zip(support, slacks)]
            right, left = sites[0], sites[-1]
            elsewhere = polynomial_product(gap(x) for x in sites[1:-1])
            all_ones = [1]*(residual+1)
            if shell:
                answer -= polynomial_product((elsewhere, gap(right), gap(left)))[residual]
                if len(right)>1:
                    right_switch = polynomial_product((elsewhere, gap(right[1:]), gap(left), all_ones))
                    answer += shift(right_switch, right[0])[residual]
                if len(left)>1:
                    left_switch = polynomial_product((elsewhere, gap(right), gap(left[:-1]), all_ones))
                    answer += shift(left_switch, left[-1]+1)[residual]
            else:
                right_pair = polynomial_product((elsewhere, gap(left), all_ones, *map(offsets, right)))
                left_pair = polynomial_product((elsewhere, gap(right), all_ones, *map(offsets, left)))
                answer += right_pair[residual] + shift(left_pair, len(left)+1)[residual]
    return answer


def main():
    rng = Random(2601)
    basis_count = gap_count = 0
    for p in range(4, 7):
        for s in range(1, p-1):
            for _ in range(30):
                selected = frozenset(i for i in range(1, 2*p) if rng.randrange(2))
                check_basis(p, s, selected)
                basis_count += 1
            for _ in range(8):
                profile = (1,) + tuple(rng.choice((1,1,1,2,3,7)) for _ in range(2*p-1))
                radius = p+rng.randrange(1, 6)
                threshold = radius-p+s+2
                clipped = tuple(min(x, threshold) for x in profile)
                exact = literal_alt(profile, radius, 2*s)
                assert gap_alt(profile, radius, 2*s) == exact
                assert literal_alt(clipped, radius, 2*s) == exact
                gap_count += 1
    print(f"{basis_count} basis identities and {gap_count} gap counts and length reductions agree.")


if __name__ == "__main__":
    main()
