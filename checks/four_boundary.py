"""Test the insertion formula for up to four linear changes against original words."""
from collections import Counter
from itertools import combinations
from math import comb

from check_all_weights import direct_volumes, heights


def increments(path):
    """Each counter records the oriented score for a separate type of new pair or quartet."""
    singles = Counter(path)
    pairs = Counter(1 + b - a for a, b in combinations(path, 2))
    triples = Counter(a - b + c for a, b, c in combinations(path, 3))
    return singles, pairs, triples


def counts(data, drift, q):
    singles, pairs, triples = data

    def accepted(hist, offset):
        return sum(count for s, count in hist.items() if s - offset <= -q
                   or s - offset >= drift + q)

    return (int(1 <= -q or 1 >= drift + q),
            accepted(singles, 0), accepted(singles, 1), accepted(pairs, 0),
            accepted(triples, 0), accepted(triples, 1))


def check():
    checks = 0
    failures = {}
    recent = {}
    for n in range(1, 15):
        weights, table = direct_volumes(n, 4)
        if n >= 5:
            old_n = n - 2
            for old, old_counts in enumerate(recent.pop(old_n)):
                u = weights[old]
                drift = old_n - 2 * u
                if drift < 0:
                    continue
                source = increments(heights(old, old_n))
                ordered = (1 << u) - 1
                sorted_source = increments(heights(ordered, old_n))
                for d, total in enumerate(table[(old << 2) | 2]):
                    q = u + 1 - d
                    value = counts(source, drift, q)
                    reference = counts(sorted_source, drift, q)
                    smaller = old_counts[d - 1] if d else 0
                    assert total - smaller == sum(value)
                    assert sum(value) <= sum(reference)
                    checks += 1
                    ball = sum(comb(n, j) for j in range(d + 1))
                    for i, (a, b) in enumerate(zip(value, reference)):
                        if a > b and table[(ordered << 2) | 2][d] < ball:
                            word = format(old, '0%db' % old_n)[::-1]
                            failures.setdefault(i, (word, n, d, value, reference))
        recent[n] = table
    print(f'{checks:,} verified insertion identities and sorted increment comparisons')
    print('First failure for each separate summand (old word, new n, radius, counts):')
    for term, example in failures.items():
        print(term, example)


if __name__ == '__main__':
    check()
