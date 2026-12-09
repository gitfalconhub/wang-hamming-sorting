"""Check the small cases of the cutoff-four, radius-two sorting theorem."""
from itertools import combinations
from math import comb


def jumps(x, n):
    """Count ordinary linear changes between successive bit positions."""
    return bin((x ^ (x >> 1)) & ((1 << (n - 1)) - 1)).count("1")


def volume(y, n):
    flips = [0] + [1 << i for i in range(n)]
    flips.extend((1 << i) | (1 << j) for i, j in combinations(range(n), 2))
    return sum(jumps(x ^ y, n) <= 4 for x in flips)


def check():
    tail_cases = 0
    for n in range(5, 10):
        sorted_counts = [volume((1 << w) - 1, n) for w in range(n + 1)]
        for y in range(1 << n):
            assert volume(y, n) <= sorted_counts[bin(y).count("1")]
            tail_cases += 1
        print(n, sorted_counts)
    for n in range(10, 45):
        for w in range(2, n - 1):
            formula = (1 + n + comb(n, 2) - comb(n - 4, 2)
                       + max(w - 3, 0) + max(n - w - 3, 0))
            assert volume((1 << w) - 1, n) == formula >= 6*n - 15
        for s in range(4):
            B = 8 - 2*s
            assert 1+s+B + s*(n-1) - comb(s, 2) + comb(B, 2) + 8 <= 6*n-15
    print(tail_cases, "exhaustive small-word cases")


if __name__ == "__main__":
    check()
