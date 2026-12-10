"""Independent check of the consecutive-marked-edge formula from original cyclic error masks."""
from collections import Counter
from math import comb


def f(m, dual=False):
    # F_m has terms t^(2i)y^(i+j), checking coefficients separately.
    out = {}
    for i in range((m+1)//2):
        length = m-1-2*i
        for j in range(length+1):
            t = m-1-2*i if dual else 2*i
            out[t,i+j] = comb(j+i,i)*comb(length-j+i,i)
    return out


def product_coefficients(left,right):
    out=Counter()
    for (i,h),v in left.items():
        for (j,d),w in right.items(): out[i+j,h+d]+=v*w
    return out


def check():
    checks=0
    for n in range(2,15):
        masks=range(1<<n)
        weights=[bin(v).count('1') for v in masks]
        ds=[v ^ ((v>>1)|((v&1)<<(n-1))) for v in masks]
        tables=[]
        for c in range(n+1):
            marked=(1<<c)-1
            raw=Counter((weights[marked^es],h) for es,h in zip(ds,weights))
            tables.append([[sum(raw[j,h] for h in range(d+1) for j in range(k+1))
                            for d in range(n+1)] for k in range(n+1)])
            if c<2: continue
            g=product_coefficients(f(n-c+1),f(c-1,dual=True))
            for k in range(c%2,n+1,2):
                for d in range(n+1):
                    delta=tables[c-2][k][d]-tables[c][k][d]
                    assert delta==g[k,d]-g[k,d-1],(n,c,k,d,delta)
                    if 2*d<n:assert delta>=0
                    checks+=1
    return checks


if __name__=='__main__': print('Exact all-radius volume gaps checked:',check())
