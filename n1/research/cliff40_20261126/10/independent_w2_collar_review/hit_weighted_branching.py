"""Exact rational certificate for a finite weighted-W5 toy overlap star."""
from fractions import Fraction as F
from math import factorial

def exp_upper(x,N=18):
    # Sum 0..N, then tail bounded by the first omitted term times
    # geometric ratio <= x/(N+2).
    assert 0<=x<N+2
    return sum((x**k/factorial(k) for k in range(N+1)),F(0)) + \
           (x**(N+1)/factorial(N+1))/(1-x/F(N+2))
# Labels: one defect with support all ten sites, nine mutually disjoint
# regular singleton labels and one restoration singleton.
supports=[set(range(10))]+[{x} for x in range(10)]
types=["defect"]+["regular"]*9+["restoration"]
A={"defect":F(2),"regular":F(2,5),"restoration":F(1,5)}
weights={"defect":F(1,100),"regular":F(3,25),"restoration":F(1,50)}
r=F(11,10)
K={}
gamma=F(0)
for i,(typ,Xi) in enumerate(zip(types,supports)):
    row={t:sum((weights[s] for s,Y in zip(types,supports) if s==t and Xi&Y),F(0))
         for t in A}
    if typ in K: assert K[typ]==row
    K[typ]=row
    lhs=r*sum((row[t]*exp_upper(A[t]) for t in A),F(0))
    assert lhs<A[typ]
    if types.index(typ)==i: print(typ,"certified lhs <",round(float(lhs),12),"budget",float(A[typ]))
for x in range(10):
    Hx=sum((weights[t]*exp_upper(A[t]) for t,Y in zip(types,supports) if x in Y),F(0))
    gamma=max(gamma,Hx)
assert gamma<F(26,100)
# A C=1 singleton alone cannot pass Eq 17, since λ>1/(4e)<1/10.
assert weights["regular"]>F(1,10) and sum((F(1,factorial(k)) for k in range(3)),F(0))>=F(5,2)
# Any common A would need r max_row<=A exp(-A)<=1/e<1/2.
assert r*sum(K["defect"].values())>1
print("all exact positive-vector inequalities passed; max rooted H < 0.26")
print("uniform Eq17 and common-A branching both ruled out for this fixture")
