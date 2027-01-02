"""Independent integer Clifford checks for the free chiral divergence, not a physical lattice test."""
from fractions import Fraction as Q
from itertools import combinations, product
def mul(a,b):
    out={}
    for A,x in a.items():
        for B,y in b.items():
            swaps=sum(1 for i in range(4) for j in range(i) if A>>i&1 and B>>j&1)
            k=A^B
            out[k]=out.get(k,0)+(-1)**swaps*x*y
    return {k:v for k,v in out.items() if v}
def add(*a):
    out={}
    for v in a:
        for k,x in v.items(): out[k]=out.get(k,0)+x
    return {k:v for k,v in out.items() if v}
def sc(c,a): return {k:c*v for k,v in a.items() if c*v}
def tr(a):return 4*a.get(0,0)
g=[{1<<i:1} for i in range(4)]
one={0:1}
g5={15:1}
P=[sc(Q(1,2),add(one,sc(e,g5))) for e in [1,-1]]
biv=[mul(g[i],g[j]) for i,j in combinations(range(4),2)]
assert add(*(mul(B,B) for B in biv))=={0:-6}
for m in range(4):
    assert add(*(mul(mul(B,g[m]),B) for B in biv))=={}
count=0
for y in product(range(-2,3),repeat=4):
    q=sum(t*t for t in y)
    if not q: continue
    s=add(*(sc(t,G) for t,G in zip(y,g)))
    # Exact color-three curvature-contracted numerator, denominator |y|^10.
    chi=add(*(sc(3,mul(mul(mul(mul(B,s),s),B),s)) for B in biv))
    assert chi==sc(-18*q,s)
    assert tr(mul(g[3],chi))==-72*q*y[3]
    for p in P:
        div=add(*(sc(-18,mul(mul(g[i],p),add(sc(q,g[i]),sc(-8*y[i],s)))) for i in range(4)))
        # |y|^10 times divergence of gamma_mu P_eta (-18 slash y |y|^-8).
        assert tr(div)==144*q
    count+=1
assert Q(1,4)/(2*(2-Q(1,4)))==Q(1,14)
assert 1-2*Q(1,14)==Q(6,7)
print(f"Exact chiral free-trace and coefficient disk check: {count} nonzero integer vectors.")
