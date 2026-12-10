"""Verify the arbitrary two-arc telescoping gap by direct word enumeration."""
from collections import Counter
from verify_arc import f,product_coefficients

def times(*terms):
    out={(0,0):1}
    for term in terms:
        out=product_coefficients(out,term)
    return out

def verify():
    tests=0
    for n in range(4,13):
        ends=[x^((x>>1)|((x&1)<<(n-1))) for x in range(1<<n)]
        weight=[bin(v).count('1') for v in range(1<<n)]
        cache={}
        def volume(m):
            if m not in cache:
                hist=Counter((weight[z^m],w) for z,w in zip(ends,weight))
                for k in range(n+1):
                    for d in range(n+1):
                        hist[k,d]+=hist[k-1,d]+hist[k,d-1]-hist[k-1,d-1]
                cache[m]=hist
            return cache[m]
        for a in range(1,n):
            for b in range(1,n-a):
                for h in range(1,(n-a-b)//2+1):
                    c=n-a-b-h
                    C=(1<<c)-1 | (((1<<h)-1)<<(c+a))
                    ref=(1<<(c-h))-1
                    g=times(f(a+1),f(b+1),f(c,True),f(h,True))
                    for i in range(1,h):
                        g.update(times({(0,0):1,(0,1):1},f(a+b+2*i),f(c-i,True),f(h-i,True)))
                    for k in range((c+h)%2,n+1,2):
                        for d in range(n+1):
                            gap=volume(ref)[k,d]-volume(C)[k,d]
                            assert gap==g[k,d]-g[k,d-1],(n,a,b,c,h,k,d)
                            if 2*d<n: assert gap>=0
                            tests+=1
    return tests
if __name__=='__main__': print('All-radius exact two-arc volume identities:',verify())
