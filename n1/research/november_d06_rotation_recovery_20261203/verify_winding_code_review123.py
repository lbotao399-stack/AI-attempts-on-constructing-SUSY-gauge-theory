"""Independent DP (no reset-map enumeration) and joint posterior density-ratio tests for R123."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial,prod
from random import Random

def char(c,x):return 1-2*((c&x).bit_count()%2)
def conv(a,b):
    n=len(a);return [sum(a[y]*b[x^y] for y in range(n)) for x in range(n)]
def fold(rows,n):
    v=[int(x==0) for x in range(n)]
    for w in rows:v=conv(v,w)
    return v
rng=Random(98345)
ntr=0;nbd=0;minmass=F(1)
for r in (1,2,3):
    n=2**r
    for seed in range(7):
        B=5+seed; rows=[]
        for i in range(B):
            w=[rng.randrange(1,7) for x in range(n)]
            # Mixed sparse, sometimes concentrated on a nonzero coset or deterministic.
            w[(i+2*seed+1)%n]+=10**(26+seed)
            rows.append(w)
        for c in range(1,n):
            # DP in (parity target, minority count); arbitrary twist target allowed.
            wt=[[0]*(B+1) for y in range(n)];wt[0][0]=1;P=F(0)
            for i,w in enumerate(rows):
                pp=sum(v for x,v in enumerate(w) if char(c,x)<0)
                majority=-1 if 2*pp>sum(w) else 1
                P+=F(min(pp,sum(w)-pp),sum(w))
                nxt=[[0]*(B+1) for y in range(n)]
                for y in range(n):
                    for x,a in enumerate(w):
                        bit=int(char(c,x)!=majority)
                        for l in range(i+1):nxt[y^x][l+bit]+=a*wt[y][l]
                wt=nxt
            for t,nt in enumerate(wt):
                z=sum(nt); assert z
                minmass=min(minmass,F(z,prod(sum(w) for w in rows)))
                # Stronger rank-r version of original bound.
                for k in range(1,B-r+1):
                    ans=F(sum(nt[k+r:]),z)
                    ub=sum((8*P)**j/factorial(j) for j in range(k,B+1))
                    assert ans<=ub
                    nbd+=1
            ntr+=1
assert minmass < F(1,10**20)
# All target, one-cell and two-cell densities. Compute mixed constrained sums
# directly by convolution, NOT the author's (character) marked numerator formula.
np=0;ns=0
for r in (1,2,3):
    n=2**r;B=7
    for seed in range(3):
        ww=[[15+rng.randrange(0,12) for _ in range(n)] for _ in range(B)]
        p=[[F(v,sum(w)) for v in w] for w in ww]
        R=[[sum(q*char(c,x) for x,q in enumerate(row)) for c in range(n)] for row in p]
        z=fold(ww,n)
        for i,j in combinations(range(B),2):
            ij=fold([w for k,w in enumerate(ww) if k!=i and k!=j],n)
            u=fold([w for k,w in enumerate(ww) if k!=i],n)
            v=fold([w for k,w in enumerate(ww) if k!=j],n)
            C=sum(prod(abs(R[k][c]) for k in range(B) if k not in (i,j)) for c in range(1,n))
            assert C<F(1,4)
            for t in range(n):
                for xi in range(n):
                    wi=ww[i][xi]*u[t^xi]
                    assert F(wi,z[t])/p[i][xi] >= F(1,2)
                    for xj in range(n):
                        wj=ww[j][xj]*v[t^xj];wij=ww[i][xi]*ww[j][xj]*ij[t^xi^xj]
                        dens=F(wij*z[t],wi*wj)
                        assert abs(dens-1)<=8*C
                        np+=1
                # Normalized two arbitrary posterior L² scores, with no stationarity or fixed centering.
                fi=[x-3+seed for x in range(n)];fj=[2*x-(t+3) for x in range(n)]
                m1,m2=[F(sum(ww[k][x]*rest[t^x]*f[x] for x in range(n)),z[t])
                       for k,rest,f in ((i,u,fi),(j,v,fj))]
                q1,q2=[F(sum(ww[k][x]*rest[t^x]*f[x]**2 for x in range(n)),z[t])
                       for k,rest,f in ((i,u,fi),(j,v,fj))]
                f12=F(sum(ww[i][x]*ww[j][y]*ij[t^x^y]*fi[x]*fj[y]
                          for x in range(n) for y in range(n)),z[t])
                assert (f12-m1*m2)**2 <= 64*C*C*q1*q2
                ns+=1
print(f'OK: {ntr} independent rank-aware closure/minority DPs, {nbd} target-specific tail comparisons, {np} posterior pair density bounds, {ns} posterior normalized-score covariance bounds.')
