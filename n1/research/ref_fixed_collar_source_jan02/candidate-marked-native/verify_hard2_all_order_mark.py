"""Exact rational check of quotient recursion and connected Gaussian coefficients.
A finite algebra diagnostic, not an actual Wilson-source simulation.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import factorial

def pairings(xs):
    if not xs:
        yield ()
        return
    a,*rest=xs
    for j,b in enumerate(rest):
        for sub in pairings(rest[:j]+rest[j+1:]):
            yield ((a,b),)+sub

def check(S):
    @lru_cache(None)
    def wick(word):
        if not word: return F(1)
        if len(word)%2: return F(0)
        return sum(S[word[0]][b]*wick(word[1:j]+word[j+1:])
                   for j,b in enumerate(word[1:],1))
    def connected(vertices):
        legs=[(v,i) for v,word in enumerate(vertices) for i in word]
        ans=F(0)
        for pairs in pairings(legs):
            p=F(1); edges=[]
            for ((v,i),(w,j)) in pairs:
                p*=S[i][j]; edges.append((v,w))
            seen={0}
            for _ in vertices:
                for v,w in edges:
                    if v in seen or w in seen: seen.update((v,w))
            if len(seen)==len(vertices): ans+=p
        return ans
    # A_j consists of an actual arbitrary multilinear test of both parities.
    A=[None,[(F(2,3),(0,0,1)),(F(-1,4),(1,))],
       [(F(-3,5),(0,1,1,1)),(F(1,7),(0,1))],
       [(F(1,9),(0,0,1,1,1)),(F(2,5),(1,1,1))]]
    def vertices(n):
        if n==0:
            yield F(1),()
            return
        # ordered lists / m! = exponential coefficient
        def rec(r, coeff, terms):
            if r==0:
                yield coeff/F(factorial(len(terms))),terms
                return
            for j in range(1,r+1):
                for c,w in A[j]:
                    yield from rec(r-j,coeff*c,terms+(w,))
        yield from rec(n,F(1),())
    def E(n,mark=()):
        return sum(c*wick(mark+sum(v,())) for c,v in vertices(n))
    den=[E(n) for n in range(4)]
    assert den[0]==1
    def norm(mark):
        q=[]
        for n in range(4):
            q.append(E(n,mark)-sum(den[j]*q[n-j] for j in range(1,n+1)))
        return q
    count=0
    # Single marked vertex including a product of coincident scalar slots.
    for word in [(0,),(1,),(0,0),(0,1),(1,1),(0,1,0)]:
        q=norm(word)
        for n in range(4):
            direct=sum(c*connected((word,)+v) for c,v in vertices(n))
            assert q[n]==direct,(word,n,q[n],direct)
            count+=1
    # Two marked vertices: covariance coefficients are connected graph sum.
    for x,y in [((0,),(1,)),((0,0),(1,)),((0,1),(0,1))]:
        qx,qy,qxy=norm(x),norm(y),norm(x+y)
        for n in range(3):
            direct=sum(c*connected((x,y)+v) for c,v in vertices(n))
            assert direct==qxy[n]-sum(qx[j]*qy[n-j] for j in range(n+1))
            count+=1
    return count

total=0
for d0,d1,c in [(1,2,F(1,3)),(2,3,F(-1,2)),(3,4,F(0)),(1,1,F(2,5))]:
    S=((F(d0),c),(c,F(d1)))
    assert d0*d1>c*c
    total+=check(S)
print(f"PASS {total} exact rational normalized/connected coefficient checks")
