"""Character of the convex ray page and the scalar-axis monomial bound."""
from collections import defaultdict
from math import gcd
from functools import lru_cache
from sys import argv

assert __debug__
@lru_cache(None)
def labels(x,y):
    return tuple((i,j) for i in range(x+1) for j in range(y+1) if gcd(i,j)==1)
@lru_cache(None)
def odd(x,y,r):
    z={(0,0,0,0):1}
    for i,j in labels(x,y):
        w=z.copy()
        for (a,b,m,c),v in z.items():
            for n in range(1,r+1-m):
                T=n*(n+1)//2
                p=a+i*T
                q=b+j*T
                if p>x or q>y:break
                for d in range(-n,n+1):
                    k=p,q,m+n,c+d
                    w[k]=w.get(k,0)+v
        z=w
    return z
@lru_cache(None)
def even(x,y,h):
    z=defaultdict(int)
    z[0,0,0,0]=1
    for i in range(x+1):
        for j in range(y+1):
            for d in (-1,0,1):
                for m in range(1,h+1):
                    for (a,b,n,c),v in list(z.items()):
                        if n==m-1 and a+i<=x and b+j<=y:
                            z[a+i,b+j,m,c+d]+=v
    return z
def counts(N,r,h):
    j=N-2*h
    x=y=j//2
    O=odd(x+1,y,r+1)
    E=even(x+1,y,h)
    def cart(r0,d,c):
        return sum(v*O.get((x+d-p,y-d-q,r0,c-t),0) for (p,q,b,t),v in E.items() if b==h)
    print('N r h',N,r,h,'center',*[cart(i,0,0)-cart(i,0,1) for i in range(r-1,r+2)],
          'neighbor',*[cart(i,1,0)-cart(i,1,1) for i in range(r-1,r+2)],flush=True)
    odd.cache_clear()
if __name__=='__main__':
    for N,r,h in [(28,10,0),(28,10,1),(28,10,2),(28,10,3),(32,14,0),(32,14,1),(22,8,0),(22,8,1)]:
        counts(N,r,h)
