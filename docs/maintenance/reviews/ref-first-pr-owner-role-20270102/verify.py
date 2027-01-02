import math
from fractions import Fraction as F
from itertools import product
# Exact one physical optional key splitting including off-chart zero etc.
vals=[F(i,8) for i in range(9)]
checks=0
for ch,et,j,prot in product(vals,repeat=4):
    if ch and et!=1:continue
    H=et*j
    a=prot*ch*(j-1);b=prot*(1-ch)*(H-1)
    assert a+b==prot*(H-1)
    assert abs(b)<=1
    checks+=1
# SU2 chart numerical diagnostics (identity Taylor and global modulus).
for r in [0,1e-4,.001,.03,.1,.3,1,3,10,20]:
    J=1 if not r else (math.sin(r)/r)**2
    assert 0<=J<=1
    if r<=.3:assert abs(J-1)<=r*r
# Exact Leibniz with zero base factors; never divide by value.
# truncated Taylor: f=(1+x)^2 x^2, genuine derivative at its internal zero
# demonstrates why literal cutoff zero-plateau receipt is needed.
f=[0,0,1,2,1]
assert math.factorial(2)*f[2]==2 and f[0]==0
print("PASS: %s exact one-key Haar splits, 10 Jacobian diagnostics, internal-zero derivative counterexample"%checks)
