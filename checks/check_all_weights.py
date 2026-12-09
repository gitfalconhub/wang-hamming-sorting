"""Replay the all-weight cutoff-two proof with Wang's original linear word counts."""
from itertools import accumulate


def direct_volumes(n, cutoff=2):
    weights = [bin(x).count("1") for x in range(1 << n)]
    edge_mask = (1 << (n - 1)) - 1
    candidates = [x for x in range(1 << n)
                  if weights[(x ^ (x >> 1)) & edge_mask] <= cutoff]
    table = []
    for center in range(1 << n):
        shells = [0] * (n + 1)
        for x in candidates:
            shells[weights[x ^ center]] += 1
        table.append(tuple(accumulate(shells[:(n + 1) // 2])))
    return weights, table


def heights(center, n):
    path = [0]
    for j in range(n):
        path.append(path[-1] + (1 if not (center >> j) & 1 else -1))
    return path[:-1]


def check():
    comparisons = insertions = bands = 0
    recent = {}
    for n in range(1, 17):
        weights, table = direct_volumes(n)
        for center, counts in enumerate(table):
            sorted_counts = table[(1 << weights[center]) - 1]
            assert all(a <= b for a, b in zip(counts, sorted_counts))
            comparisons += len(counts)
        if n >= 3:
            old_n = n - 2
            for old, old_counts in enumerate(recent.pop(old_n)):
                ones = weights[old]
                drift = old_n - 2 * ones
                if drift < 0:
                    continue
                path = heights(old, old_n)
                sorted_path = heights((1 << ones) - 1, old_n)
                new_counts = table[(old << 2) | 2]  # 0,1 then the old word, low bit first
                for radius, total in enumerate(new_counts):
                    q = ones + 1 - radius
                    extra = int(1 <= -q or 1 >= drift + q)
                    for h in (0, 1):
                        low, high = h - q, drift + h + q
                        visits = sum(low < s < high for s in path)
                        minimal = sum(low < s < high for s in sorted_path)
                        assert minimal <= visits
                        extra += old_n - visits
                        bands += 1
                    smaller = old_counts[radius - 1] if radius else 0
                    assert smaller + extra == total
                    insertions += 1
        recent[n] = table
    print(f"{comparisons:,} original-word center/radius comparisons through length 16")
    print(f"{insertions:,} insertion identities and {bands:,} separate band comparisons")


if __name__ == '__main__':
    check()
