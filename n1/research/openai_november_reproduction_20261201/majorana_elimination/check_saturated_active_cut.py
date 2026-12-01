"""Replay saturated cut, potential zeros, and Lipschitz certificate."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random

def pf(a):
    if not a: return Q(1)
    return sum((-1)**(j+1)*a[0][j]*pf([[a[k][l] for l in range(len(a)) if l not in (0,j)]
        for k in range(len(a)) if k not in (0,j)]) for j in range(1,len(a)))
def minor(a,i,j):
    return [[a[k][l] for l in range(len(a)) if l not in (i,j)]
             for k in range(len(a)) if k not in (i,j)]
def cof(a,i,j):
    if i>j: return -cof(a,j,i)
    if i==j:return Q(0)
    return (-1)**(i+j)*pf(minor(a,i,j))
rng=Random(32)
checks=0
for n in (4,6,8):
    for cut in range(2,n,2):
        for itr in range(20):
            a=[[Q(0) for j in range(n)] for i in range(n)]
            for i,j in combinations(range(n),2):
                a[i][j]=Q(rng.randint(-2,2), 4*n)
                a[j][i]=-a[i][j]
            if itr%4==0:
                for j in range(n): a[0][j]=a[j][0]=Q(0)
                assert pf(a)==0
                checks+=1
            b=[[v if (i<cut)==(j<cut) else Q(0) for j,v in enumerate(r)] for i,r in enumerate(a)]
            # 1/2 nuclear norm is bounded by triangle over elementary skew blocks.
            s=sum(abs(a[i][j]) for i in range(cut) for j in range(cut,n))
            for i,j in combinations(range(n),2):
                assert abs(cof(a,i,j)-cof(b,i,j)) <= s
                checks+=1
                if i<cut<=j:
                    assert cof(b,i,j)==0
                    checks+=1
            # Exact directional derivative by deleting two indices.
            i,j=0,n-1
            c=[r[:] for r in a]
            c[i][j]+=Q(1,13); c[j][i]-=Q(1,13)
            assert 13*(pf(c)-pf(a))==-cof(a,i,j)
            checks+=1
print(f"{checks} exact sparse saturated-cut and singular cofactor checks passed")
