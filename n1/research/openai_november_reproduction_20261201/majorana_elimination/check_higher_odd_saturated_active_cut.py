"""Exact check of the odd/odd saturated-border cut and exterior alternation."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random

def pf(a):
    if not a: return Q(1)
    return sum((-1)**(j+1)*a[0][j]*pf([[a[k][l] for l in range(len(a)) if l not in (0,j)]
                                      for k in range(len(a)) if k not in (0,j)])
               for j in range(1,len(a)) if a[0][j])
def skew(n, data):
    a=[[Q(0) for _ in range(n)] for _ in range(n)]
    for i,j,v in data:
        a[i][j]=v; a[j][i]=-v
    return a
def border(a,u,d):
    return [row + list(uc) for row,uc in zip(a, zip(*u))] + [
        [-z for z in col]+row for col,row in zip(u,d)
    ]
def vec(n,i):return [Q(k==i) for k in range(n)]
rng=Random(33)
checks=0
for na,nb in ((4,4),(4,6),(6,4)):
    n=na+nb
    for am,bm in ((1,1),(1,3),(3,1),(3,3),(2,2)):
        s=am+bm
        srcs = [vec(n,k) for k in list(range(am))+list(range(na,na+bm))]
        for it in range(12):
            a=skew(n, ( (i,j,Q(rng.randint(-3,3),7)) for i,j in combinations(range(n),2)
                        if (i<na)==(j<na) ))
            d=skew(s, ( (i,j,Q(rng.randint(-3,3),7)) for i,j in combinations(range(s),2)
                        if (i<am)==(j<am) ))
            y=pf(border(a,srcs,d))
            if am%2:
                assert y==0
                checks+=1
            d0=[[Q(0)]*s for _ in range(s)]
            z=pf(border(a,srcs,d0))
            swap=srcs[:];swap[0],swap[1]=swap[1],swap[0]
            assert pf(border(a,swap,d0))==-z
            duplicate=srcs[:];duplicate[1]=duplicate[0]
            assert pf(border(a,duplicate,d0))==0
            checks+=2
print(f"{checks} exact higher-source parity-cut and alternation checks passed")
