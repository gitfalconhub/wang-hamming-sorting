"""Independent extrapolation check using the lower corrections in SecondBoundary.
Adapted from gitfalconhub/wang-hamming-sorting bb31c89 checks/check_marked_runs.py.
Read lower_marked_runs --records on standard input.
"""

from collections import Counter
from functools import lru_cache
from itertools import groupby
from math import comb
import sys


def rows(bits, d):
    # Each digit counts a fixed mismatch for a fixed initial bit and rank.
    width = 28
    if any(comb(len(bits)-1, r) >= (1 << width) for r in range(5)):
        raise ArithmeticError("digit bound exceeded")
    for first in (0, 1):
        a = [1 << (width*(int(bits[0]) != first)), 0, 0, 0, 0]
        for bit in map(int, bits[1:]):
            a = [(v + (a[r-1] if r else 0)) << (width*((first ^ (r & 1)) != bit))
                 for r, v in enumerate(a)]
        for r, v in enumerate(a):
            v >>= width*(d+1)
            j = 1
            while v:
                count = v % (1 << width)
                if count:
                    yield first, r, j, count
                j += 1
                v >>= width


def lower(b, r, M, q):
    # Twice the actual count minus twice the mixed polynomial, q <= 0.
    actual = 2*int(q == 0 and (r < 4 or b == 0))
    if r == 0 and b == 0:
        poly = 2*(M-q+1)+(q-1)*(M+1-q)*(M-q)
    elif r == 0:
        poly = 2*(q+1)+(M-q-1)*(q+1)*q
    elif r == 1:
        poly = 2*(1+q*(M-q))
    elif r == 2:
        poly = 2*(M+1-q if b == 0 else q+1)
    elif r == 3:
        poly = 2
    else:
        poly = 0
    return actual-poly


@lru_cache(maxsize=8192)
def corrections(bits, d, M0):
    terms = list(rows(bits, d))
    return tuple(sum(c*lower(b, r, M, h-j)
                     for b, r, j, c in terms
                     for h in range(1, min(j, len(bits)+M-2*d-1)+1))
                 for M in range(M0, M0+6))


def gaps(bits, d, padding):
    w = bits.count("1")
    t = sum(bits[:j].count("1")*bits[j+1:].count("1")
            for j, b in enumerate(bits) if b == "0")
    actual = corrections(bits, d, padding)
    grouped = corrections("1"*w, d, padding+len(bits)-w)
    if any((a-g) % 2 for a, g in zip(actual, grouped)):
        raise ArithmeticError("odd difference of doubled correction sums")
    return [4*(len(bits)+padding+i-2*d-1)*t + (a-g)//2
            for i, (a, g) in enumerate(zip(actual, grouped))]


def main():
    seen = Counter()
    for line in sys.stdin:
        B, mark, *data = line.split()
        i = int(mark)
        runs = [len(list(g)) for _, g in groupby(B)]
        p = (len(runs)+1)//2
        E = len(B)-len(runs)
        d = p+E-2
        if not (set(B) == set("01") and B[0] == B[-1] == "1" and p >= 3 and
                0 <= i < len(B) and B[i] != (B+"0")[i-1] and B[i] != (B+"0")[i+1]):
            raise ValueError((B, i))
        seen[sum(k > 1 for k in runs)] += 1
        before = gaps(B, d, max(1, E-2))
        after = gaps(B[:i+1]+B[i:], d, max(1, E-2))
        values = [0]*max(0, 3-E) + [b-a for a, b in zip(before, after)]
        result = values[:5]+[values[5]-values[4]]
        if result != list(map(int, data)):
            raise ArithmeticError((B, i, result, data))
    if seen != {0:5, 1:50, 2:550, 3:4000, 4:60000}:
        raise ValueError(seen)
    print("Verified extrapolations by shell corrections for", sum(seen.values()), "domains.")


if __name__ == "__main__":
    main()
