#!/usr/bin/env python3
"""Replay the piecewise cubic formula for the neutral one-to-two slope."""

from collections import Counter
from itertools import product
from math import comb
from random import Random

from check_neutral_growth import neutral_gap


def factor(index):
    """Return matrix terms indexed by (change degree, q degree, mask, denominator)."""
    bit = 1 - index % 2
    matrix = [[Counter() for _ in range(2)] for _ in range(2)]
    if index == 0:
        for b in range(2):
            matrix[b][b][2, 1, 0, 0] = 1
        matrix[1 - bit][1 - bit][0, 1, 0, -1] = -1
        matrix[0][1][1, 1, 0, 0] = 1
        matrix[1][0][1, 2, 0, 0] = 1
    else:
        mask = 1 << (index - 1)
        for b in range(2):
            matrix[b][b][0, 0, mask if b != bit else 0, 0] = 1
            matrix[b][b][2, 1, 0, 1] = 1
            matrix[b][b][2, 0, mask, 1] = -1
            mismatch = (1 - b) != bit
            matrix[b][1-b][1, int(mismatch), 0, 1] = 1
            matrix[b][1-b][1, int(mismatch), mask, 1] = -1
    return matrix


def multiply(left, right):
    result = [[Counter() for _ in range(2)] for _ in range(2)]
    for i, j, k in product(range(2), repeat=3):
        for (ta, qa, sa, da), a in left[i][k].items():
            if a:
                for (tb, qb, sb, db), b in right[k][j].items():
                    if b and ta + tb <= 4:
                        result[i][j][ta + tb, qa + qb, sa | sb, da + db] += a * b
    return result


def numerator(order):
    matrix = [[Counter({(0, 0, 0, 0): int(i == j)}) for j in range(2)] for i in range(2)]
    for i in order:
        matrix = multiply(matrix, factor(i))
    result = Counter()
    for b in range(2):
        for (t, q, mask, denom), value in matrix[b][b].items():
            if value:
                assert t in (0, 2, 4)
                power = 4 - (denom + 1)
                assert 0 <= power <= 4
                for j in range(power + 1):
                    result[mask, q + j] += value * (-1)**j * comb(power, j)
    return result


def coefficients(m):
    values = numerator(list(range(0, m, 2)) + list(range(1, m, 2)))
    values.subtract(numerator(range(m)))
    result = {key: value for key, value in values.items() if value}
    assert all(0 <= j <= 5 for (_, j) in result)
    return result


def cubic(values, rest_lengths, radius):
    subset_sums = [0]
    for length in rest_lengths:
        subset_sums += [length + subtotal for subtotal in subset_sums]
    result = 0
    for (mask, j), multiplier in values.items():
        remaining_radius = radius - subset_sums[mask] - j
        if remaining_radius >= 0:
            result += multiplier * comb(remaining_radius + 3, 3)
    return result


def check_formula(values, rest_lengths):
    old = neutral_gap((1,) + rest_lengths)
    new = neutral_gap((2,) + rest_lengths)
    for radius in range(len(old)):
        assert cubic(values, rest_lengths, radius) == new[radius] - old[radius], (
            rest_lengths, radius, cubic(values, rest_lengths, radius), new[radius] - old[radius])
    return len(old)


def main():
    random = Random(491521)
    checked = 0
    for m in range(4, 13, 2):
        values = coefficients(m)
        for _ in range(25):
            rest_lengths = tuple(random.randint(1, 4) for _ in range(m - 1))
            checked += check_formula(values, rest_lengths)
        print(f"{m:2d} runs: {len(values):5,d} nonzero terms at {len({mask for mask, _ in values}):4,d} subsets")
    print(f"Agreed with the exact neutral transfer trace at {checked:,} radii.")


if __name__ == "__main__":
    main()
