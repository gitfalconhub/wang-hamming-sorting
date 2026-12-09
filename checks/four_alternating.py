"""Audit the alternating-prefix comparison using ordinary linear word counts."""
from collections import Counter
from functools import lru_cache
from itertools import accumulate, combinations
from math import comb


@lru_cache(None)
def volumes(word, cutoff):
    counts = Counter({(0, 0, None): 1})
    for digit in word:
        new_counts = Counter()
        for (distance, changes, last), count in counts.items():
            for bit in "01":
                change = changes + (last is not None and bit != last)
                if change <= cutoff:
                    new_counts[distance + (bit != digit), change, bit] += count
        counts = new_counts
    shells = [0] * (len(word) + 1)
    for (distance, _, _), count in counts.items():
        shells[distance] += count
    return tuple(accumulate(shells))


def ball(word, k, d):
    return 0 if d < 0 else volumes(word, k)[min(d, len(word))]


def heights(word):
    return [0] + list(accumulate(1 if x == "0" else -1 for x in word))


def indicator(word, q):
    b = word.count("0") - word.count("1")
    return lambda x: int(x <= -q or x >= b+q)


def scored(heights, accept):
    return sum(map(accept, heights)) + sum(accept(i-j+l) for i,j,l in combinations(heights, 3))


def g(word, q):
    return scored([h-1 for h in heights(word)], indicator(word, q))


def f_coefficients(base, q):
    I = indicator(base, q)
    B = heights(base)[:-1]
    first = I(0)+I(1)+sum(I(x-1) for x in B)+sum(I(y-x)+I(1+y-x) for x,y in combinations(B,2))
    second = sum(I(x) for x in [-1,0,1,2])+sum(2*I(x)+I(x-1)+I(x+1) for x in B)
    third = I(-1)+3*I(0)+3*I(1)+I(2)
    return scored(B, I), first, second, third


def audits():
    cases = a1 = a2 = increments = 0
    for n in range(13):
        for u in range(n//2+1):
            z, b = n-u, n-2*u
            base = "1"*u+"0"*z
            for q in range(-b//2, u+8):
                if b+2*q <= 0:
                    continue
                coeffs = f_coefficients(base,q)
                for m in range(8):
                    word = "01"*m+base
                    d = u-q+m
                    f = sum(comb(m,k)*c for k,c in enumerate(coeffs))
                    assert f == ball(word,3,d) <= ball("0"*len(word),3,d)
                    assert ball(word,4,d) <= ball("1"*(u+m)+"0"*(z+m),4,d)
                    assert ball("01"+word,4,d+1)-ball(word,4,d) == f+g(word,q)
                    cases += 1
            for q in range(-b//2, u+3):
                if b+2*q <= 0:
                    continue
                if u:
                    assert g("0"+"1"*u+"0"*(z-1), q) <= g(base,q)
                    a2 += 1
                if n > 9:
                    continue
                sorted_gain = g("01"+base,q)-g(base,q)
                for ones in combinations(range(n),u):
                    bits=["0"]*n
                    for i in ones:
                        bits[i]="1"
                    word="".join(bits)
                    assert g("01"+word,q)-g(word,q) <= sorted_gain
                    assert ball("01"+word,4,u-q+1)-ball(word,4,u-q) == ball(word,3,u-q)+g(word,q)
                    a1 += 1
                    increments += 1

    original = "0011"*3
    rotations = lambda x: {x[i:]+x[:i] for i in range(len(x))}
    tails = {p[2:] for p in rotations(original) if p.startswith("01")}
    assert tails == {"1001100110"}
    tail = next(iter(tails))
    assert g(tail,1) == 139 and max(g(v,1) for v in rotations(tail) if v.startswith("01")) == 133
    swap = str.maketrans("01","10")
    dihedral = set().union(*(rotations(v) for v in (tail, tail[::-1], tail.translate(swap), tail[::-1].translate(swap))))
    assert max(g(v,1) for v in dihedral if v.startswith("01")) == 135
    print(f"{cases} paired cutoff-three and cutoff-four family comparisons, including negative base radii")
    print(f"{a1} A1, {a2} A2, and {increments} original-word insertion comparisons")
    print("All cyclic deletion choices in 001100110011 give the 139 versus 133 obstruction.")


if __name__ == "__main__":
    audits()
