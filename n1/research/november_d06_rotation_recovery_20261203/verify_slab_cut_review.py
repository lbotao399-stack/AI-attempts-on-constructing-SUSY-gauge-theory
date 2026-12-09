"""Referee-only exact finite sanity checks (not a Wilson continuum simulation)."""
from fractions import Fraction as F
from itertools import product
from collections import Counter

n = 3
pairs = tuple(product(range(n), repeat=2))
def mat(fn): return tuple(tuple(F(fn(j,i)) for i in range(n)) for j in range(n))
def mm(a,b): return mat(lambda j,i: sum(a[j][k]*b[k][i] for k in range(n)))
def sub(a,b): return mat(lambda j,i: a[j][i]-b[j][i])
def norm2(a): return sum(a[j][i]**2 for j,i in pairs)
I = mat(lambda j,i: int(j==i))
stats=Counter()
for lams in [(F(1),F(2,3),F(1,4)),(F(2,3),F(1),F(1)),(F(1,4),F(3,4),F(7,8))]:
    X=mat(lambda j,i: lams[i] if j==i else 0)
    for v in [(1,-2,3),(2,1,-1)]:
        P=sub(I,mat(lambda j,i: F(v[j]*v[i], sum(x*x for x in v))))
        assert mm(P,P)==P and mm(X,P)!=mm(P,X)
        Q=sub(I,P)
        for seed in [1,2,3]:
            A=mat(lambda j,i: ((2*j+seed*i+2*j*i+seed)%7-3) * F(1,seed+j+1))
            for N,L in [(10,3),(12,3),(16,5),(20,3)]:
                M=N//2-L
                bb=[mat(lambda j,i:lams[j]**u * A[j][i] * lams[i]**(M-u)) for u in range(M+1)]
                cc=[mm(mm(P,b),P) for b in bb]
                Z=sum(x**N for x in lams)
                eta=max(max(norm2(mm(Q,b)),norm2(mm(b,Q))) for b in bb)/Z
                price=max(map(norm2,bb))/Z
                # crude bound 16 eta*price for either half pairing, 64 for both endpoint measures
                for u,(b,c) in enumerate(zip(bb,cc)):
                    assert norm2(c)<=norm2(b) and norm2(sub(b,c)) <= 4*eta*Z
                    stats["both_sided_bounds"]+=1
                for t in range(L,N-L+1):
                    s=t-L
                    um,up=s//2,(s+1)//2
                    exact, approx, pos = [], [], []
                    for j,i in pairs:
                        d=(A[j][i]**2*lams[j]**s*lams[i]**(2*M-s))/Z
                        assert d==bb[um][j][i]*bb[up][j][i]/Z
                        a=cc[um][j][i]*cc[up][j][i]/Z
                        forward=lams[j]<=lams[i]
                        ix=0 if forward else M
                        ratio=lams[j]/lams[i] if forward else lams[i]/lams[j]
                        wt=ratio**(s if forward else 2*M-s)
                        assert wt<=1 and wt*bb[ix][j][i]**2/Z==d
                        b=wt*cc[ix][j][i]**2/Z
                        assert b>=0
                        if a<0: stats["negative_odd_approx_entries"]+=1; assert s%2
                        stats["exact_entrywise_pair_identities"]+=1
                        exact.append(d); approx.append(a); pos.append(b)
                    for vals,constant,key in [(approx,16,"adjacent_TV"),(pos,64,"positive_endpoint_TV")]:
                        tv=sum(abs(d-a) for d,a in zip(exact,vals))
                        assert tv*tv<=constant*eta*price
                        stats[key]+=1
                    stats["odd" if s%2 else "even"]+=1
assert stats["negative_odd_approx_entries"]>0
print(dict(sorted(stats.items())))
