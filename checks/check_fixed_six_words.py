"""Reconstruct the six-run certificate's predictions and compare with Wang's linear counts."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product

from fixed_six_runs import coefficients, ramp_terms


def linear_volumes(center):
    # State uses the last candidate bit, ordinary linear jumps, and distance.
    states = Counter({(bit, 0, int(bit != center[0])): 1 for bit in (0, 1)})
    for target in center[1:]:
        nxt = Counter()
        for (last, jumps, distance), count in states.items():
            for bit in (0, 1):
                nxt[bit, jumps + (last != bit), distance + (target != bit)] += count
        states = nxt
    n = len(center)
    rows = [[0] * (n + 1) for _ in range(n + 1)]
    for (_, j, r), count in states.items():
        rows[j][r] += count
    for row in rows:
        for d in range(1, n + 1):
            row[d] += row[d - 1]
    for k in range(1, n + 1):
        for d in range(n + 1):
            rows[k][d] += rows[k - 1][d]
    return rows


@lru_cache(None)
def kernel(length):
    # Coefficient at x^length of 1/(1-t² z x²/((1-x)(1-zx))).
    if not length:
        return {(0, 0): 1}
    row = Counter()
    for allocated in range(2, length + 1):
        for (k, h), count in kernel(length - allocated).items():
            for power in range(1, allocated):
                row[k + 2, h + power] += count
    return row


def check_profile(runs):
    coeffs = coefficients(runs)
    rows = {k: ramp_terms(coeffs, k) for k in {k for row in coeffs.values() for k, h in row}}

    @lru_cache(None)
    def neutral(gaps, k, d):
        return sum(value * max(0, d - h + 1 - sum(x*s for x, s in zip(gaps, subset)))
                   for subset, h, value in rows.get(k, ()))

    total = 0
    for gaps in [(0, 0, 0), (2, 0, 1), (0, 1, 3), (1, 3, 2), (3, 3, 3), (2, 5, 0)]:
        center = sum(([1] * p + [0] * (1 + g) for p, g in zip(runs, gaps)), [])
        n = len(center)
        ref = linear_volumes([1] * sum(runs) + [0] * (n - sum(runs)))
        original = linear_volumes(center)
        corrections = Counter()
        for indices in product(*(range(g + 1) for g in gaps)):
            residual = tuple(g - i for g, i in zip(gaps, indices))
            for terms in product(*(kernel(i).items() for i in indices)):
                ((k1, h1), a), ((k2, h2), b), ((k3, h3), c) = terms
                corrections[residual, k1 + k2 + k3, h1 + h2 + h3] += a*b*c
        for k in range(0, n + 1, 2):
            for d in range(n + 1):
                restored = sum(w * neutral(residual, k - ck, d - ch)
                               for (residual, ck, ch), w in corrections.items())
                assert restored == ref[k][d] - original[k][d], (runs, gaps, k, d)
                total += 1
    return total


if __name__ == '__main__':
    checks = sum(check_profile(runs) for runs in combinations_with_replacement(range(1, 5), 3))
    print(f'{checks:,} restored coefficients equal original linear volume differences.')
