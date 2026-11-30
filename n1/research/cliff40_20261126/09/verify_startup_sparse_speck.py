"""Exact finite algebra controls, not a physical Monte Carlo or Lean chart proof."""
from fractions import Fraction as Q
from itertools import product
from math import factorial
import random
rng=random.Random(541)
# Fee exponent, avoiding numerical exp.
count=0
for n,beta,gain,fee,slack in product(range(1,5),range(2,6),range(1,4),range(4),range(3)):
    if fee>beta*gain: continue
    charge=n*gain+slack
    assert -beta*charge+fee*n<=-(beta*gain-fee)*n
    count+=1
print("forced exponent controls",count)

# Per-monomial Taylor remainder bound and finite difference recover.
for trial in range(200):
    dim=4
    coeff={x:Q(rng.randint(-6,6),7) for x in product(range(4),repeat=dim) if sum(x)<=5}
    coeff={x:a for x,a in coeff.items() if a}
    t=Q(1,9); q=Q(1,3)
    def mon(x,u):
        s=Q(1)
        for n,v in zip(x,u): s*=v**n
        return s
    def p(u,low=False):
        return sum(a*mon(x,u) for x,a in coeff.items() if not low or sum(x)<=2)
    def e(i,c):
        u=[Q(0)]*dim;u[i]=c;return u
    z=e(0,0)
    H=sum(abs(a)*q**sum(x) for x,a in coeff.items() if sum(x)>=3)
    assert H<=q**3*sum(abs(a) for x,a in coeff.items() if sum(x)>=3)
    # explicit reconstruction of the low polynomial plus an error bounded per node
    C=sum(abs(a)*t**sum(x) for x,a in coeff.items() if sum(x)>=3)
    for i in range(dim):
        u=e(i,t);v=e(i,-t)
        b=tuple(int(j==i) for j in range(dim))
        d=tuple(2*int(j==i) for j in range(dim))
        assert p(u,True)-p(v,True)==2*t*coeff.get(b,0)
        assert p(u,True)+p(v,True)-2*p(z,True)==2*t*t*coeff.get(d,0)
        assert abs((p(u)-p(v))-(p(u,True)-p(v,True)))<=2*C
        for j in range(i):
            w=e(j,t);both=[a+b for a,b in zip(u,w)]
            m=tuple(int(k in (i,j)) for k in range(dim))
            assert p(both,True)-p(u,True)-p(w,True)+p(z,True)==t*t*coeff.get(m,0)
            assert abs((p(both)-p(u)-p(w)+p(z))-(p(both,True)-p(u,True)-p(w,True)+p(z,True)))<=4*C
    # Each monomial guard reads only its occupied bonds; 2 colors per bond toy.
    u=[Q(rng.randint(-3,3),10) for _ in range(dim)]
    g=[Q(1),Q(1)]
    def guarded(x):
        v=Q(1)
        for b in {i//2 for i,n in enumerate(x) if n}: v*=g[b]
        return v
    assert sum(a*mon(x,u)*guarded(x) for x,a in coeff.items())==p(u)
    for x in coeff: assert len({i//2 for i,n in enumerate(x) if n})<=sum(x)
print("Taylor/guard fixtures 200")
# off-ticket extension is deliberately not equal.
u=(Q(1),Q(1)); g=(Q(0),Q(1))
old=(u[0]+u[1])*g[0]*g[1]
new=u[0]*g[0]+u[1]*g[1]
assert old==0 and new==1
print("off-ticket negative PASS")
# Actual SU2 one-face scalar surplus in fundamental normalization.
for k in range(2,102):
    q=Q(1,k)
    a=(1-q*q)/(1+q*q)
    b=2*q/(1+q*q)
    assert a*a+b*b==1
    val=1-a-b*b/2-b**4/8
    assert val==(1-a)**3*(a+3)/8 and val>0
print("SU2 startup surplus exact 100")
