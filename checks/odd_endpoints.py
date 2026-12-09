"""Verify both odd-cutoff rotation formulas by Wang's original linear word counts."""
from collections import Counter
from functools import lru_cache


def shifted(poly, dt=0, dq=0, factor=1):
    return Counter({(t + dt, q + dq): factor * c for (t, q), c in poly.items()})


def add(*polys):
    out = Counter()
    for poly in polys:
        out.update(poly)
    return Counter({p: c for p, c in out.items() if c})


def multiply(left, right):
    out = Counter()
    for (t, q), v in left.items():
        for (t1, q1), w in right.items():
            out[t + t1, q + q1] += v*w
    return out


@lru_cache(None)
def F(j):
    if j == 0:
        return Counter()
    if j == 1:
        return Counter({(0, 0): 1})
    return add(F(j - 1), shifted(F(j - 1), dq=1), shifted(F(j - 2), dq=1, factor=-1),
               shifted(F(j - 2), dt=2, dq=1))


def H(j):
    return add(F(j + 1), shifted(F(j + 1), dq=1), shifted(F(j), dq=1, factor=-1))


def cumulative(table):
    for j, row in enumerate(table):
        for d in range(1, len(row)):
            row[d] += row[d - 1]
    for j in range(1, len(table)):
        for d in range(len(table[j])):
            table[j][d] += table[j - 1][d]


@lru_cache(None)
def count(center):
    n = len(center)
    y = int(center, 2)
    tables = [[[0]*(n+3) for _ in range(n+3)] for _ in range(3)]
    ordinary, zero, one = tables
    for word in range(1 << n):
        j = ((word ^ (word >> 1)) & ((1 << (n - 1)) - 1)).bit_count()
        r = (word ^ y).bit_count()
        ordinary[j][r] += 1
        zero[j + (word & 1)][r] += 1
        one[j + (1 - (word & 1))][r + 2] += 1
    for table in tables:
        cumulative(table)
    return tables


def check():
    cases = 0
    obstructions = 0
    for n in range(1, 13):
        for middle in range(1, n + 1):
            for a in range(n - middle + 1):
                b = n - middle - a
                ordinary_poly = multiply(multiply(F(a), F(middle)), F(b))
                for edge, inner in [('0', '1'), ('1', '0')]:
                    y = edge*a + inner*middle + edge*b
                    ordered = '1'*y.count('1') + '0'*y.count('0')
                    ordinary, zero, one = count(y)
                    ref, rz, ro = count(ordered)
                    f, h = (a, b) if edge == '0' else (b, a)
                    endpoint_poly = multiply(multiply(F(f), F(middle)), H(h))
                    for k in range(1, n + 3, 2):
                        for d in range((n + 1)//2):
                            vp = ordinary_poly[k-1, d] - ordinary_poly[k-1, d-2]
                            gp = endpoint_poly[k-1, d+1] - endpoint_poly[k-1, d-1]
                            assert vp == ref[k][d] - ordinary[k][d] and vp >= 0
                            assert gp == rz[k][d+1]+ro[k][d+1]-zero[k][d+1]-one[k][d+1] and gp >= 0
                            cases += 1
        if n >= 5:
            _, _, one = count('0'*(n-2) + '11')
            _, _, ref_one = count('11' + '0'*(n-2))
            assert one[3][3] == n+1 and ref_one[3][3] == 5
            obstructions += 1
    for center, expected in [('0010', (11, 1)), ('0100', (10, 1)), ('1000', (11, 1))]:
        _, zero, one = count(center)
        assert (zero[3][2], one[3][2]) == expected
    print(f'{cases:,} original-word checks for each identity, plus {obstructions} separate-ending witnesses.')


if __name__ == '__main__':
    check()
