#!/usr/bin/env python3
"""Compare exact neutral transfer traces and literal linear-word counts."""

from collections import Counter
from functools import cache
from itertools import accumulate, combinations, product
from random import Random


def neutral_run(length, bit):
    matrix = [[Counter() for _ in range(2)] for _ in range(2)]
    for previous, current in product(range(2), repeat=2):
        for q in range(length):
            matrix[previous][current][q + (current != bit), previous != current] += 1
        if previous == current:
            for q in range(1, length):
                matrix[previous][previous][q, 0] -= 1
                matrix[previous][previous][q, 2] += 1
    return matrix


def multiply(left, right):
    result = [[Counter() for _ in range(2)] for _ in range(2)]
    for i, j, k in product(range(2), repeat=3):
        for (qa, ta), a in left[i][k].items():
            if a:
                for (qb, tb), b in right[k][j].items():
                    if ta + tb <= 4 and b:
                        result[i][j][qa + qb, ta + tb] += a * b
    return result


def neutral_trace(runs, order):
    matrix = [[Counter({(0, 0): int(i == j)}) for j in range(2)] for i in range(2)]
    for i in order:
        matrix = multiply(matrix, neutral_run(runs[i], 1 - i % 2))
    return [
        sum(matrix[b][b][q, t] for b in range(2) for t in (0, 2, 4))
        for q in range(sum(runs) + 1)
    ]


def neutral_gap(runs):
    original = neutral_trace(runs, range(len(runs)))
    sorted_order = list(range(0, len(runs), 2)) + list(range(1, len(runs), 2))
    ordered = neutral_trace(runs, sorted_order)
    return list(accumulate(b - a for a, b in zip(original, ordered)))


@cache
def candidates(n, cutoff):
    mask = (1 << n) - 1
    words = []
    suffixes = [mask ^ ((1 << i) - 1) for i in range(1, n)]
    for jumps in range(cutoff + 1):
        for toggles in combinations(suffixes, jumps):
            word = 0
            for toggle in toggles:
                word ^= toggle
            words.extend((word, mask ^ word))
    return words


def center_word(runs):
    word = 0
    position = 0
    for i, length in enumerate(runs):
        if not i % 2:
            word |= ((1 << length) - 1) << position
        position += length
    return word


@cache
def literal_gap(runs, cutoff):
    n = sum(runs)
    center = center_word(runs)
    ordered = (1 << center.bit_count()) - 1
    shell = [0] * (n + 1)
    for word in candidates(n, cutoff):
        shell[(word ^ ordered).bit_count()] += 1
        shell[(word ^ center).bit_count()] -= 1
    return list(accumulate(shell))


def restoring_correction(runs, radius):
    result = 0
    for i, length in enumerate(runs):
        for removed in range(2, length):
            shortened = runs[:i] + (length - removed,) + runs[i + 1:]
            cutoff_two = literal_gap(shortened, 2)
            result += sum(cutoff_two[r] for r in range(radius - removed + 1, radius)
                          if 0 <= r < len(cutoff_two))
    return result


def check_pair(runs):
    assert runs[0] == 1
    extended = (2,) + runs[1:]
    original = literal_gap(runs, 4)
    grown = literal_gap(extended, 4)
    neutral = neutral_gap(runs)
    neutral_grown = neutral_gap(extended)
    visited = 0
    for radius in range((sum(runs) + 1) // 2):
        correction = restoring_correction(runs, radius)
        correction_grown = restoring_correction(extended, radius)
        assert original[radius] == neutral[radius] + correction, (runs, radius)
        assert grown[radius] == neutral_grown[radius] + correction_grown, (runs, radius)
        assert correction_grown >= correction, (runs, radius, correction, correction_grown)
        assert neutral_grown[radius] >= neutral[radius], (
            runs, radius, neutral[radius], neutral_grown[radius])
        visited += 1
    return visited


def main():
    witness = (1, 1, 3, 3, 3, 3, 2, 1)
    profiles = {witness, (1, 1, 1, 3, 2, 2, 2, 1), (1, 1, 1, 4, 2, 2, 2, 1)}
    profiles.update((1,) + rest for m in range(4, 11, 2)
                    for rest in product((1, 2), repeat=m - 1) if sum(rest) <= 15)
    random = Random(491521)
    for _ in range(300):
        m = random.choice((4, 6, 8, 10, 12))
        lengths = [1] * m
        for _ in range(random.randrange(19 - m)):
            lengths[random.randrange(1, m)] += 1
        profiles.add(tuple(lengths))
    checked = sum(check_pair(runs) for runs in sorted(profiles))
    print(f"Verified {checked:,} radii at {len(profiles):,} marked profiles.")


if __name__ == "__main__":
    main()
