"""Exact finite controls; not a computation of the actual conditional Haar law."""
from fractions import Fraction as F
from itertools import product
import sympy as sp

# Two different normalized site tag distributions with zero atoms.  A bond
# factor may depend on both inside and outside tags.  Exterior terms equal.
ext = [F(1,3), F(2,3)]
inside = [[F(1), F(0)], [F(0), F(1)]]
a = F(1,5)
outside_price = [F(2,7), F(4,7)]
base = sum(x*y for x,y in zip(ext,outside_price))
for masks in product([a,F(1)], repeat=4):
    k = [sum(ext[x]*outside_price[x]*sum(w[t]*masks[2*x+t]
          for t in range(2)) for x in range(2)) for w in inside]
    assert all(a*base <= v <= base for v in k)
    assert a*k[1] <= k[0] and a*k[0] <= k[1]
print("normalized correlated tag interval: 16 exact cases including zero masses")

# Local events of small probability; local deterministic remainder must cancel
# its own event probability, not be inflated by 1/p0.
for n in [2,3,10,100]:
    p=F(1,n)
    C=F(4)
    d=F(3,7)
    h=F(2,5)
    g=C*h+d
    E=p*h
    assert g==C/p*E+d
    assert p*g==C*E+p*d
    assert C/p*E+d/p>g
print("event-weight cancellation: 4 exact tests")

# All coarse paths between adjacent roots use each positive fine directional
# edge at most once, including wrapped coarse bonds.  Cell-internal sets
# partition the intra-cell edges; no product of local event probabilities.
for L,N in [(3,2),(3,3),(5,2)]:
    seen=set()
    for X in product(range(N),repeat=4):
        root=[L*x for x in X]
        for mu in range(4):
            for t in range(L):
                x=root.copy();x[mu]=(x[mu]+t)%(L*N)
                key=(tuple(x),mu)
                assert key not in seen
                seen.add(key)
    assert len(seen)==4*N**4*L
print("fine root-path multiplicity: 3 exact periodic geometries")

d,C,Cp,n,q,s,p,L,g=sp.symbols('d C Cp n q s p L g',positive=True)
# Verify the algebraic combination and reserve allocation identities.
assert sp.expand(Cp*(C/p*s+12*d*d*n)-Cp*C/p*s-12*Cp*d*d*n)==0
assert sp.expand(q+L*s-g*(q+Cp*C/p*s)-((1-g)*q+(L-g*Cp*C/p)*s))==0
print("symbolic pin-gap reserve identities: PASS")

# Genuine constant noncommuting coarse SU(2) links: exact quaternion algebra.
def qmul(a,b):
    x,u=a[0],sp.Matrix(a[1:]); y,v=b[0],sp.Matrix(b[1:])
    w=x*v+y*u+u.cross(v)
    return (sp.expand(x*y-u.dot(v)),*(sp.expand(t) for t in w))
def qconj(a): return (a[0], *(-x for x in a[1:]))
x,y=sp.symbols('x y')
u=(x,y,0,0);v=(x,0,y,0)
comm=qmul(qmul(qmul(u,v),qconj(u)),qconj(v))
assert sp.rem(comm[0]-(1-2*y**4), x*x+y*y-1, x)==0
extents=(6,8,3,2);period=(2,4,1,2)
orbits={}
for site in product(*(range(n) for n in extents)):
    key=tuple(i%q for i,q in zip(site,period))
    orbits[key]=orbits.get(key,0)+1
assert len(orbits)==16 and set(orbits.values())=={18}
c,alpha,p,L,delta=sp.symbols('c alpha p L delta',positive=True)
K=3*(c+4*delta)**2+2*p/L**4*(alpha*c+(L+4*alpha)*delta)**2
C1=6+4*p*alpha**2/L**4; C2=96+4*p*(L+4*alpha)**2/L**4
assert sp.expand(C1*c*c+C2*delta*delta-K-3*(c-4*delta)**2-2*p/L**4*(alpha*c-(L+4*alpha)*delta)**2)==0
print("periodic curved domain: exact quaternion, 16 orbits, and quadratic reserve PASS")
