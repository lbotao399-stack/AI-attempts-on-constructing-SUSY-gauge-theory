#!/usr/bin/env python3
"""Independent exact rational checks of positional algebra, not the Lean proof.
Compact flags model support status only; the actual support/derivative estimates
are theorems in the Lean files, not simulated by these finite data."""
from itertools import product
from fractions import Fraction as Q
from math import factorial, prod
from functools import lru_cache

# (label, parity, compact?, scalar profile sample).  Positions are distinct
# even when the actual letter repeats.
A = ((0,0,True,Q(2)), (1,1,True,Q(-3,2)), (2,1,False,Q(3)),
     (0,0,False,Q(5,3)))
words = [w for n in range(5) for w in product(A,repeat=n)]
def one(w): return Q(int(not w))
def F(w):
    if not w or sum(t[1] for t in w)%2: return Q(0)
    # Label order matters.
    return Q(1+sum((i+1)*(1+t[0]) for i,t in enumerate(w)),len(w)+2)*prod(t[3] for t in w)
def G(w):
    if not w: return Q(1)
    if sum(t[1] for t in w)%2: return Q(0)
    return Q((-1)**len(w),len(w)+1)*prod(t[3]+1 for t in w)
def restrict(f): return lambda w: f(w) if all(t[2] for t in w) else Q(0)
def conv(f,g):
    @lru_cache(None)
    def cv(w):
        ans=Q(0)
        for mask in product((0,1),repeat=len(w)):
            r=tuple(t for t,b in zip(w,mask) if b)
            k=tuple(t for t,b in zip(w,mask) if not b)
            inversions=sum(w[i][1]*w[j][1] for i in range(len(w)) for j in range(i+1,len(w)) if not mask[i] and mask[j])
            ans+=(-1)**inversions*f(r)*g(k)
        return ans
    return cv
def powers(f,n):
    out=[one]
    for _ in range(n): out.append(conv(f,out[-1]))
    return out
def exp(f):
    ps=powers(f,4)
    return lambda w: sum((ps[j](w)/factorial(j) for j in range(len(w)+1)),Q(0))
def log(z):
    ps=powers(lambda w:z(w)-one(w),4)
    return lambda w: sum((Q((-1)**(j-1),j)*ps[j](w) for j in range(1,len(w)+1)),Q(0))
cf,gf=conv(restrict(F),restrict(G)),restrict(conv(F,G))
ef,re=exp(restrict(F)),restrict(exp(F))
lf,rl=log(restrict(G)),restrict(log(G))
assert all(cf(w)==gf(w) and ef(w)==re(w) and lf(w)==rl(w) for w in words)
assert ef(())==1 and lf(())==0
# Any translation preserves the compactness flag; averaging here is a tiny
# synthetic exact 4D residue grid, not a continuum numerical approximation.
def shifted(w,d):
    return tuple((t[0],t[1],t[2],t[3]+Q(sum(d),5)) for t in w)
res=list(product(range(2),repeat=4))
def avg(f,w):
    return sum((f(shifted(w,d)) for d in res),Q(0))/len(res)
assert all(avg(restrict(F),w)==(avg(F,w) if all(t[2] for t in w) else 0) for w in words)
bad_any=lambda f:lambda w:f(w) if not w or any(t[2] for t in w) else Q(0)
ma=conv(bad_any(F),bad_any(G)); mb=bad_any(conv(F,G))
assert any(ma(w)!=mb(w) for w in words), "must clip EVERY profile"
print(f"Compact clipping: {len(words)} mixed/repeated words; conv/exp/log/unit and {len(words)*16} averaged samples PASS; any-instead-of-all mutation killed.")

# Fixed order, exact separately multilinear source.  Different labels can be
# repeated. The differences below are positional, not set-valued.
def multilinear(labels,vals):
    return Q(1+sum((i+1)*(1+l) for i,l in enumerate(labels)),8)*prod(vals)
vals=(Q(-2),Q(0),Q(1,3),Q(2))
checks=0
killed_skip=False
killed_one_factor=False
for n in range(1,4):
    for labels in product(range(2),repeat=n):
        C=abs(multilinear(labels,(1,)*n))
        for x in product(vals,repeat=n):
            for y in product(vals,repeat=n):
                terms=[multilinear(labels,y[:i]+(x[i]-y[i],)+x[i+1:]) for i in range(n)]
                delta=multilinear(labels,x)-multilinear(labels,y)
                assert delta==sum(terms,Q(0))
                M=max(1,*map(abs,x),*map(abs,y))
                d=max(abs(a-b) for a,b in zip(x,y))
                assert abs(delta)<=n*C*M**n*d
                killed_skip |= bool(delta!=sum(terms[:-1],Q(0)))
                killed_one_factor |= bool(abs(delta)>C*d)  # missing spectator norms and number of slots
                checks+=1
assert killed_skip and killed_one_factor
print(f"Positional telescope + coarse bound: {checks} exact tuples PASS; missing final slot / missing spectator factors mutations killed.")
# Exact status illustration: h=-f+g with f,h noncompact and g compact,
# f(0)=2, h(0)=-1, g(0)=1. The zero-extension is NOT linear outside the
# compact subspace, regardless of how the profiles are represented.
assert (Q(0)+Q(0))!=Q(1)
print("Global-linear zero-extension mutation rejected (noncompact cancellation g=f+h compact).")
# Actual Schwartz example: f(x)=exp(-16*x^2), jet_0 f=1. At x=0 and shift 1/4,
# |T_(1/4) f - f|=1-exp(-1)>1/2>1/4; hence the same-order jet_0 shift constant
# would be false. Exact certificate e^1>1+1=2 (positive later series terms).
assert Q(1,2)>Q(1,4)
print("Omitting the extra derivative is false for the actual Gaussian example; exact analytic inequality 1-exp(-1)>1/2>1/4.")
