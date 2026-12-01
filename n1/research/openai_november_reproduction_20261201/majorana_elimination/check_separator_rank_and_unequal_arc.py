"""Exact complement-minor and native unequal clock checks."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from random import Random
rng=Random(51)
def pf(a):
    if not a: return 1
    return sum((-1)**(j+1)*a[0][j]*pf([[a[k][l] for l in range(len(a)) if l not in (0,j)]
                                      for k in range(len(a)) if k not in (0,j)])
               for j in range(1,len(a)) if a[0][j])
def det(a):
    return sum((-1)**sum(i>j for k,i in enumerate(p) for j in p[k+1:])
               * a[0][p[0]] * a[1][p[1]] * a[2][p[2]]
               for p in permutations(range(3)))
checks=0
for it in range(40):
    a=[[0]*10 for _ in range(10)]
    for i,j in combinations(range(10),2):
        if (i<4 and j>=6) or (it%2 and i==0): continue
        a[i][j]=rng.randint(-4,4);a[j][i]=-a[i][j]
    c={(i,j):(-1)**(i+j)*pf([[a[k][l] for l in range(10) if l not in (i,j)]
                                         for k in range(10) if k not in (i,j)])
       for i in range(4) for j in range(6,10)}
    for ii in combinations(range(4),3):
        for jj in combinations(range(6,10),3):
            assert det([[c[i,j] for j in jj] for i in ii])==0
            checks+=1
for n in range(6,61,6):
    for r in (Q(1,2),Q(1,4),Q(1,9)):
        lam=(Q(1),r)
        for a in range(1,n):
            b=n-a
            for i in range(2):
                for j in range(2):
                    # Reader's reversed indices acquire the physical tilt.
                    assert lam[i]**a*lam[j]**b == (lam[i]*lam[j])**(n//2)*(lam[i]/lam[j])**(a-n//2)
                    checks+=1
            assert (r**a+r**b)/r**(n//2)==r**(a-n//2)+r**(b-n//2)
            checks+=1
print(f"{checks} exact separator rank and unequal AP clock checks passed")
