"""Independent ordinary cutoff-four counts for the optional-pair checks.

The distance polynomial of each rank and terminal bit occupies packed
base-2^28 digits. No shell charges or score-loss recurrences are used.
"""
from collections import Counter
from functools import lru_cache
from itertools import groupby, combinations_with_replacement
from math import comb
from pathlib import Path
import sys

if not __debug__:
    raise ValueError("Assertions are required")
D = 28
MASK = (1 << D)-1

def advance(state,x):
    return tuple((state[2*r+b]+(state[2*r-1-b] if r else 0)) << (D*(b!=x))
                 for r in range(5) for b in range(2))

@lru_cache(maxsize=16384)
def prefix(bits):
    if len(bits)==1:
        return (1 << (D*int(bits)),1 << (D*(1-int(bits))))+(0,)*8
    return advance(prefix(bits[:-1]),int(bits[-1]))

@lru_cache(maxsize=30000)
def volumes(B,d,M):
    n=len(B)+M
    assert 2*sum(comb(n+5,r) for r in range(5))<=MASK
    state=prefix(B)
    for _ in range(M):
        state=advance(state,0)
    factor=((1 << (D*(d+1)))-1)//MASK
    v=[]
    for i in range(7):
        if i:
            state=advance(state,0)
        v.append(((sum(state)*factor) >> (D*d)) & MASK)
    return v

@lru_cache(maxsize=16000)
def gap(B,d,M,reduced):
    actual=volumes(B,d,M)
    grouped=volumes('1'*B.count('1'),d,len(B)+M-B.count('1'))
    # Rank four and last bit 0 force first bit 0.
    digits=prefix(B)[8]
    result=[]
    for j,(a,b) in enumerate(zip(actual,grouped)):
        credit=sum((digits >> (h*D)) & MASK for h in range(d+1,len(B)+M+j-d)) if reduced else 0
        result.append(b-a-credit)
    return result

@lru_cache(maxsize=32000)
def delta(spec,order):
    if '+' in spec:
        left=delta(spec.replace('+','/',1),order)
        right=delta(spec.replace('+','',1),order)
        return [x-y for x,y in zip(left,right)]
    head,tail=spec.split('*')
    pos=len(head.replace('/','01'))+1
    C='1'+(head+tail).replace('/','01')
    B=C[:pos]+C[pos+1:]
    i=pos-int(C[pos]=='1')
    assert (B+'0')[i-1]!=B[i] and (B+'0')[i+1]!=B[i]
    assert B[:i]+B[i]+B[i:]==C
    runs=[(b,len(list(gr))) for b,gr in groupby(C)]
    colors=''.join(b for b,j in runs if j>1)
    assert len(colors)>=6 and ''.join(b for b,_ in groupby(colors))==order
    assert B[0]==B[-1]==C[0]==C[-1]=='1'
    p=(len(runs)+1)//2
    N=len(C)-2*p+1
    d=p+N-3
    M=N-3
    assert len(B)+M==2*d+1
    reduced=len(order)>2
    v=[y-x for x,y in zip(gap(B,d,M,reduced),gap(C,d,M,reduced))]
    k=3 if reduced else 4
    assert all(v[j]-v[j-1]==v[k+1]-v[k] for j in range(k+2,7))
    return v[:k+1]+[v[k+1]-v[k]]

def verify(root,order):
    counts=Counter()
    with (root/(order+'.txt')).open() as f:
        for line in f:
            spec,*v=line.split()
            assert delta(spec,order)==list(map(int,v)),(spec,order)
            counts[spec.count('+')]+=1
    factor=comb(5,len(order)-1)
    assert counts=={0:12*factor,1:144*factor,2:996*factor}
    print('Matched ordinary predictions',order,dict(counts),flush=True)
    if len(order)>2:
        return
    for k in [3,4]:
        n=0
        for x in range(1,6) if order=='10' else [6]:
            e=order[0]*x+order[-1]*(6-x)
            for i in range(6):
                for a in combinations_with_replacement(range(7),k):
                    spec=''.join('+'*a.count(j)+'/'*(j>0 and e[j-1]==c)+'*'*(i==j)+c
                                 for j,c in enumerate(e))+'+'*a.count(6)+'/'*(e[-1]=='0')
                    v=delta(spec,order)
                    assert min(v)>=0 and v[-1]==0,(spec,order,k,v)
                    n+=1
        print('Six extras, active degree',k,'matched',n,flush=True)

def regressions():
    def check(B,i,d,M,want,removed):
        C=B[:i]+B[i]+B[i:]
        for flag,v in [(False,want),(True,removed)]:
            if v is None:
                continue
            a,b=gap(B,d,M,flag),gap(C,d,M,flag)
            assert [y-x for x,y in zip(a,b)][:len(v)]==v
    check('10100100110011',1,8,3,[378,413,402,398,403,409,415],None)
    check('10011001001001',0,8,3,[378],[130])
    check('11011001101101',12,8,3,[351],[114])
    check('10110011011001',0,8,3,[351],[114])
    check('10110110011001',0,8,3,[355],[108])
    check('10011011011011',0,8,3,[374],[114])
    check('10110010011011',0,8,3,[347],[87])
    check('1011011011011001',1,9,3,[522],[160])
    for q in range(16):
        B='1'+'01'*q+'011'*5
        h=110+33*q+7*comb(q,2)-3*comb(q,3)
        check(B,2*q,q+9,3,[29835] if q==15 else None,[h])
        if q==15:
            C=B[:2*q]+'1'+B[2*q:]
            assert (volumes(B,q+9,3)[0],volumes(C,q+9,3)[0])==(213053,192419)
        assert (h<0)==(q==15)
    print('Early decline and all fixed regressions passed',flush=True)

if __name__=='__main__':
    regressions()
    for order in ['1010','101','010','10','1','0']:
        verify(Path(sys.argv[1]),order)
