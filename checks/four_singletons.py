"""Compare the three-isolated-ones trace coefficient with ordinary word counts."""
from collections import defaultdict
from itertools import accumulate, combinations_with_replacement


def counts(center):
    states = {(int(first != center[0]), 0, first): 1 for first in (0, 1)}
    for bit in center[1:]:
        after = defaultdict(int)
        for (distance, changes, last), multiplicity in states.items():
            for new in (0, 1):
                k = changes + int(new != last)
                if k <= 4:
                    after[distance + int(new != bit), k, new] += multiplicity
        states = after
    shells = [0] * (len(center) + 1)
    for (distance, _, _), multiplicity in states.items():
        shells[distance] += multiplicity
    return list(accumulate(shells))


def product(*factors):
    p = [1]
    for factor in factors:
        if not factor:
            return []
        q = [0] * (len(p) + len(factor) - 1)
        for j, value in enumerate(p):
            for k, other in enumerate(factor):
                q[j + k] += value * other
        p = q
    return p


def doubled_gap(a, b, c):
    n = a+b+c+3
    coeff = [0] * (n+1)

    def add(*factors):
        for degree, value in enumerate(product(*factors)):
            coeff[degree] += value

    add((2, 0, 2), [1]*a, [1]*b, [1]*c)
    for a, b, c in ((a, b, c), (b, c, a), (c, a, b)):
        add((1, 1), (0, a), [1]*(a-1), [1]*b, [1]*c)
        bracket = [1] + [4]*(b+c-1) + [1]
        bracket[b] += 1
        bracket[c] += 1
        add([j*(a-1-j) for j in range(a)], bracket)

    return product(coeff, (1, 1), (1, 1), (1, -1))[:n+1]


def check():
    coefficients = eligible = profiles = 0
    for a, b, c in combinations_with_replacement(range(1, 14), 3):
        y = [0]*a + [1] + [0]*b + [1] + [0]*c + [1]
        base = counts(y)
        ordered = counts(sorted(y))
        predicted = doubled_gap(a, b, c)
        assert predicted == [2*(x-t) for x, t in zip(ordered, base)]
        coefficients += len(predicted)
        assert all(v >= 0 for v in predicted[:(len(y)+1)//2])
        eligible += (len(y)+1)//2
        profiles += 1
    print(coefficients, "exact coefficients reproduced")
    print(eligible, "proper-radius comparisons across", profiles, "three-gap profiles")


if __name__ == "__main__":
    check()
