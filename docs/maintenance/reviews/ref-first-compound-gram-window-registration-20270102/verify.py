from fractions import Fraction as F
from itertools import combinations
import random
rng=random.Random(6421)
# Structural row support, distinct coefficient read and frozen offsets.
# Deliberately include crossing rows outside window and inactive identities.
for trial in range(100):
    n=9; m=12
    P=[set(rng.sample(range(n),rng.randrange(1,5))) for _ in range(m)]
    reads=[{r}|set(rng.sample(range(m),2)) for r in range(m)]
    active=set(rng.sample(range(n),6))
    window=set(rng.sample(range(n),3))
    # physical read values and one deliberately unrelated row
    h=[F(rng.randrange(-3,4)) for _ in range(m)]
    def L(values):
        return [[sum(values[k] for k in reads[r])*(q+1) if q in P[r]&active else F(0) for q in range(n)] for r in range(m)]
    def A(mat,i,j):
        return sum(row[i]*row[j] for row in mat)+(i==j and i not in active)
    mat=L(h)
    for i in range(n):
      for j in range(n):
        assert A(mat,i,j)==sum(mat[r][i]*mat[r][j] for r in range(m) if i in P[r] and j in P[r])+(i==j and i not in active)
    rows={r for r in range(m) if window&P[r]}
    bank=set().union(*(reads[r] for r in rows))
    h2=[x if i in bank else x+7 for i,x in enumerate(h)]
    mat2=L(h2)
    for i in window:
        # same retained row footprint gives complete j window read;
        # f also depends on original read set, not only window.
        f=lambda values,r:sum(values[k]**2 for k in reads[r])
        assert sum(mat[r][i]*f(h,r) for r in range(m))==sum(mat2[r][i]*f(h2,r) for r in range(m))
        for j in window:assert A(mat,i,j)==A(mat2,i,j)
print("PASS: 8100 exact structural Gram entries, 900 window entries, 300 full-offset RHS comparisons")
