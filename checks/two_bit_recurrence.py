"""Check the two-coordinate recurrence directly on small linear words at every radius."""
from functools import lru_cache
from itertools import accumulate


@lru_cache(None)
def volumes(length, cutoff):
    weights = [bin(x).count("1") for x in range(1 << length)]
    edges = (1 << (length - 1)) - 1
    candidates = [x for x in range(1 << length)
                  if weights[(x ^ (x >> 1)) & edges] <= cutoff]
    table = []
    for center in range(1 << length):
        shells = [0] * (length + 1)
        for candidate in candidates:
            shells[weights[center ^ candidate]] += 1
        table.append(tuple(accumulate(shells)))
    return table


def check():
    comparisons = 0
    for n in range(1, 9):
        for k in range(3, n + 4):
            for y in range(1 << n):
                endings01 = volumes(n + 2, k)[y | (1 << (n + 1))]
                endings00 = volumes(n + 2, k - 1)[y]
                old = [volumes(n, k - j)[y] for j in range(4)]
                for d in range(n + 1):
                    lhs = endings01[d + 1] + old[2][d] + old[3][d]
                    rhs = endings00[d + 1] + old[0][d] + old[1][d]
                    assert lhs == rhs, (n, k, d, y)
                    comparisons += 1
        volumes.cache_clear()
    print(f"{comparisons:,} original-word two-coordinate identities verified")


if __name__ == "__main__":
    check()
