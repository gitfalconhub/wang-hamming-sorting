"""Test the six-run polynomial against Wang's original linear word counts."""
from itertools import accumulate, product as tuples

from four_singletons import counts, product


def interval(length):
    return [1] * length


def bumps(a, b):
    result = [0] * (max(a, b) + 1)
    result[a] += 1
    result[b] += 1
    return result


def fourfold_gain(lengths):
    n = sum(lengths)
    coeffs = [0] * (n - 3)
    def add(scale, *factors):
        for j, value in enumerate(product(*factors)):
            coeffs[j] += scale * value

    add(4, (1, 0, 1), *(interval(x) for x in lengths))
    eligible = True
    for i in range(6):
        a, v, p, q, r, w = lengths[i:] + lengths[:i]
        e = [j * (a - 1 - j) for j in range(a)]
        add(2 * a, (0, 1), interval(a - 1), interval(v+w),
            interval(p), interval(q), interval(r))
        add(2, e, bumps(0, q), interval(p+r), interval(v), interval(w))
        add(2, e, bumps(p, v), interval(q), interval(r), interval(w))
        add(2, e, bumps(r, w), interval(q), interval(p), interval(v))
        if a >= 3:
            eligible &= (q <= max(p+r, v, w) and
                         abs(p-v) <= max(q, r, w) and
                         abs(r-w) <= max(q, p, v))
    return product(coeffs, (1, 1), (1, 1), (1, -1)), eligible


def check():
    profiles = eligible_profiles = coefficients = verified = 0
    for lengths in tuples(range(1, 5), repeat=6):
        if any(lengths[k:] + lengths[:k] < lengths for k in range(6)):
            continue
        center = [i % 2 for i, length in enumerate(lengths) for _ in range(length)]
        gain, eligible = fourfold_gain(lengths)
        n = len(center)
        observed = [4 * (a-b) for a, b in zip(counts(sorted(center)), counts(center))]
        assert gain + [0] == observed
        assert all(value >= 0 for value in accumulate(gain))
        assert all(value >= 0 for d, value in enumerate(gain) if 2*d+max(lengths) < n)
        profiles += 1
        coefficients += len(observed)
        if max(lengths) <= 2 * min(lengths):
            assert eligible
        if eligible:
            eligible_profiles += 1
            assert all(value >= 0 for value in gain[:(n+1)//2])
            verified += (n+1)//2

    print(f"{coefficients} exact original-word comparisons for {profiles} cyclic profiles")
    print(f"{verified} proper radii in {eligible_profiles} profiles satisfying the theorem")


if __name__ == "__main__":
    check()
