"""Fixed-weight sorting for six cyclic runs. Standard-library exact rational certificate.

The input triple records the three positive ones-run lengths. All three zero-run lengths
vary independently from one to infinity. Use --smt for a second integer solver.
"""
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement, product
from math import gcd

CORNERS = tuple(product((0, 1), repeat=3))

@lru_cache(None)
def seed(runs, gaps):
    """Divide the original cyclic trace difference by (1-t²)(1-y)²."""
    bits = ''.join('1' * length + '0' * (gap + 1) for length, gap in zip(runs, gaps))
    n = len(bits)
    center = int(bits, 2)
    reference = (1 << sum(runs)) - 1
    trace = Counter()
    for word in range(1 << n):
        rotate = ((word << 1) % (1 << n)) + (word >> (n - 1))
        jumps = (word ^ rotate).bit_count()
        trace[jumps, (word ^ reference).bit_count()] += 1
        trace[jumps, (word ^ center).bit_count()] -= 1
    quotient = Counter()
    for k in range(0, n + 1, 2):
        first = second = 0
        for h in range(n + 1):
            first += trace[k, h]
            second += first
            quotient[k, h] = second + quotient[k - 2, h]
    assert not any(v and (k > n - 2 or h > n - 2) for (k, h), v in quotient.items())
    return {degree: value for degree, value in quotient.items() if value}


def coefficients(runs, base=(0, 0, 0)):
    """Coefficients of the eight signed numerators, keyed by subset and (k,h)."""
    out = {}
    for subset in CORNERS:
        numer = Counter()
        for corner in CORNERS:
            gaps = tuple(v + w for v, w in zip(base, corner))
            shift = sum(not in_s and not bit for in_s, bit in zip(subset, corner))
            sign = (-1) ** (sum(subset) + 3 - sum(corner))
            for (k, h), v in seed(runs, gaps).items():
                numer[k, h+shift] += sign*v
        out[subset] = {p:v for p,v in numer.items() if v}
    return out


def ramp_terms(coefs, k):
    return [(sub, h, v) for sub, numer in coefs.items()
            for (degree, h), v in numer.items() if degree == k]



def det3(r, s, t):
    return (r[0] * (s[1]*t[2] - s[2]*t[1])
            - r[1] * (s[0]*t[2] - s[2]*t[0])
            + r[2] * (s[0]*t[1] - s[1]*t[0]))


def cross(rows):
    return tuple((-1)**i * det3(*(r[:i]+r[i+1:] for r in rows)) for i in range(4))


def dot(r, v):
    return sum(a*b for a,b in zip(r,v))


def inside(v, u, n, ordered):
    a,b,c,d = v
    return min(v) >= 0 and 2*d <= n*u+a+b+c and (not ordered or a <= b <= c)


def normalize(v, u):
    h = reduce(gcd, v, u)
    return tuple(x//h for x in v),u//h


def verify_vertices(runs):
    base = (0, 0, 0)
    coeff = coefficients(runs, base)
    n = sum(runs)+1
    ordered = len(set(zip(runs, base))) == 1
    levels = defaultdict(set)
    terms = {}
    for k in sorted({k for numer in coeff.values() for k,h in numer}):
        terms[k] = []
        for sub,h,w in ramp_terms(coeff,k):
            normal = tuple(-v for v in sub)+(1,)
            levels[normal].add(h-1)
            terms[k].append((normal,h-1,w))
    for i in range(4):
        levels[tuple(int(i==j) for j in range(4))].add(0)
        levels[tuple(int(i==j) for j in range(4))].add(1)
    levels[-1,-1,-1,2].add(n)
    if ordered:
        levels[-1,1,0,0].add(0)
        levels[0,-1,1,0].add(0)
    vertices,rays=set(),set()
    for rows in combinations(levels,4):
        cofactors = tuple(tuple((-1)**i * v for v in cross(rows[:i]+rows[i+1:])) for i in range(4))
        denom = dot(rows[0], cofactors[0])
        if not denom:
            continue
        sign = 1 if denom>0 else -1
        for b in product(*(levels[r] for r in rows)):
            v = tuple(sign*sum(b[i]*cofactors[i][j] for i in range(4)) for j in range(4))
            feasible = inside(v,abs(denom),n,ordered)
            feasible = feasible and all(x == 0 or x >= abs(denom) for x in v)
            if feasible:
                vertices.add(normalize(v,abs(denom)))
    for rows in combinations(levels,3):
        v = cross(rows)
        if not any(v):
            continue
        for w in [v,tuple(-z for z in v)]:
            if inside(w,0,n,ordered):
                rays.add(normalize(w,0))
    for v,u in vertices|rays:
        for k, row in terms.items():
            gap = sum(w*max(0,dot(norm,v)-b*u) for norm,b,w in row)
            # Integer-valued affine hinges need only exceed -1 on each real
            # cell. Its recession slope must still be nonnegative.
            fails = gap < 0
            if u:
                fails = gap <= -u
            if fails:
                raise AssertionError((runs,base,k,v,u,gap))
    return len(vertices),len(rays),len(terms)


def verify_smt(runs):
    """A direct integer formulation without a partition, vertices or a symmetry restriction."""
    import z3

    coeff = coefficients(runs)
    gaps = z3.Ints('a b c')
    d = z3.Int('d')
    degrees = sorted({k for row in coeff.values() for k, _ in row})
    for k in degrees:
        solver = z3.SolverFor('QF_LIA')
        solver.add(*(a >= 0 for a in gaps), d >= 0, 2*d <= sum(runs) + 1 + sum(gaps))
        values = []
        for subset, h, weight in ramp_terms(coeff, k):
            arg = d - sum(g for g, used in zip(gaps, subset) if used) - h + 1
            values.append(weight * z3.If(arg > 0, arg, 0))
        solver.add(sum(values) < 0)
        assert solver.check() == z3.unsat, (runs, k)
    return len(degrees)


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--smt', action='store_true', help='use the independent Z3 integer test')
    parser.add_argument('--max-run', type=int, choices=range(1, 5), default=4)
    options = parser.parse_args()
    totals = [0, 0, 0]
    for runs in combinations_with_replacement(range(1, options.max_run + 1), 3):
        if options.smt:
            report = (0, 0, verify_smt(runs))
        else:
            report = verify_vertices(runs)
        print(runs, report, flush=True)
        totals = [x + y for x, y in zip(totals, report)]
    print('Per-profile totals (vertices, rays, degrees):', tuple(totals))
