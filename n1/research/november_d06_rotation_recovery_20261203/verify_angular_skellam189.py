"""Exact finite guards of angular Skellam reduction, not a Wilson-limit proof."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial

degree_checks = 0
for z in [F(0), F(1)] + [F(k,17) for k in range(1,17)]:
    r = 2*z-1
    w = [F(1),r]
    for j in range(2,35):
        w.append(2*r*w[-1]-w[-2])
    for d in range(35):
        lhs = sum(w[abs(2*k-d)]*comb(d,k) for k in range(d+1))
        assert lhs * F(1,4)**d / factorial(d) == (r/2)**d/factorial(d)
        degree_checks += 1

moment_checks = 0
for i,j in product(range(31),range(1,12)):
    u=F(i,j)
    raw=[F(1),u,u*u+u,u**3+3*u*u+u,u**4+6*u**3+7*u*u+u]
    assert sum((-1)**k*comb(4,k)*raw[k]*raw[4-k] for k in range(5)) == 2*u+12*u*u
    assert (1+u)**4 <= 8*(1+u**4)
    moment_checks += 1

# Conditioning on sites 2 and 5 leaves two interacting but independent 2-site
# blocks in this rational Ising ring; not a model of Wilson spectral gaps.
X=list(product([-1,1], repeat=6))
weights={x:3**sum(x[i]==x[(i+1)%6] for i in range(6)) for x in X}
def avg_subset(f,active,x):
    fiber=[y for y in X if all(x[k]==y[k] for k in range(6) if k not in active)]
    return F(sum(weights[y]*f(y) for y in fiber),sum(weights[y] for y in fiber))
block_checks=0
for (a,b,c) in product(range(6),range(6),range(3)):
    blocks=({c%6,(c+1)%6},{(c+3)%6,(c+4)%6})
    if a not in blocks[0] or b not in blocks[1]:
        continue
    near=False
    a2=(a+1)%6 if (a+1)%6 in blocks[0] else (a-1)%6
    for x in X:
        f=lambda y:y[a]
        g=lambda y:y[b]
        assert avg_subset(lambda y:f(y)*g(y), blocks[0]|blocks[1],x) == avg_subset(f,blocks[0]|blocks[1],x)*avg_subset(g,blocks[0]|blocks[1],x)
        near|=avg_subset(lambda y:y[a]*y[a2],blocks[0]|blocks[1],x)!=avg_subset(lambda y:y[a],blocks[0]|blocks[1],x)*avg_subset(lambda y:y[a2],blocks[0]|blocks[1],x)
        block_checks+=1
    assert near

# Actual integer shell parity guard: the radial term need not vanish on odd shells.
rad=10
S={}
for k in product(range(-rad,rad+1),repeat=4):
    n=sum(x*x for x in k)
    if n<=rad*rad:
        S[n]=S.get(n,0)+2*sum(x**4 for x in k)-n*n
assert all(v==0 for n,v in S.items() if n%2==0)
assert S[1]!=0
assert F(547,16)-8-F(11,5)-F(2,5)==F(1887,80)
logs=0
for i,j in product(range(1,30),range(1,12)):
    eta, alpha=F(i,200),F(j,180)
    lam=F(1,60)+3*eta-alpha
    assert -F(1,15)-12*eta+4*lam==-4*alpha
    logs+=1
print(f"{degree_checks} exact Skellam-Chebyshev coefficients, {moment_checks} fourth-moment pairs, "
      f"{block_checks} interacting within-box/product-across-box controls, {len(S)} integer radius shells, "
      f"{logs} logarithmic endpoint checks and one exact weak-price exponent")
