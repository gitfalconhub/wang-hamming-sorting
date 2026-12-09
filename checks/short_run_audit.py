"""Check short-run recurrences and the rooted four-change shell directly."""
from functools import lru_cache
from itertools import product

from four_alternating import ball


@lru_cache(None)
def gap(word, k, d):
    return ball("1"*word.count("1")+"0"*word.count("0"), k, d)-ball(word, k, d)


@lru_cache(None)
def four_change_masks(n, c):
    return tuple(x for x in range(1 << n)
                 if (x & 1) == (x >> (n-1)) == 1-c
                 and bin((x ^ (x>>1)) & ((1<<(n-1))-1)).count("1") == 4)


def shell(word, c, d):
    target = int(word, 2)
    return sum(bin(target ^ x).count("1") == d for x in four_change_masks(len(word), c))


def run_profile(word):
    return sum(x != y for x,y in zip(word,word[1:]+word[:1]))


def check():
    singleton = recurrences = corrections = tiny = cap_cases = 0
    for n in range(1,11):
        for digits in product("01",repeat=n):
            w = "".join(digits)
            for c in "01":
                for d in range((n+1)//2):
                    old = ball(w,4,d)
                    assert ball(c+w,4,d)-old == ball(w,3,d-1)-shell(w,int(c),d)
                    if w[0] != c and w[-1] != c and d <= 2:
                        assert gap(c+w,4,d) >= gap(w,4,d)
                        tiny += 1
                    singleton += 1
                if w[0] == c or w[-1] == c:
                    continue
                for l in range(1,5):
                    center = c*l+w
                    prev = center[1:]
                    new = c+center
                    m = run_profile(center)
                    for d in range((len(center)+1)//2):
                        step = gap(new,4,d)-gap(center,4,d)
                        base = gap(center,4,d-1)-gap(prev,4,d-1)+gap(prev,2,d-1)
                        assert step == base
                        recurrences += 1
                        if l >= d-2:
                            assert step >= 0
                            cap_cases += 1
                        if m>=4 and d==l:
                            correction = -d if m==4 else int(m==6)
                            assert step == correction+sum(gap(center,2,j) for j in range(d))
                            assert step >= 0
                            corrections += 1
    assert shell("01010",1,2)==0 and shell("11000",1,2)==1
    assert gap("01010",3,1)==1
    print(f"{singleton} direct insertion identities, {recurrences} run recurrences, "
          f"and {corrections} first short-run corrections")
    print(f"{tiny} radius-at-most-two singleton slopes and {cap_cases} cap-bound slopes")


if __name__=="__main__":
    check()
