"""Exact Pauli/traces and first-Wilson-band-gap checks."""
import sympy as S
from fractions import Fraction as F
from itertools import product
z=S.diag(1,-1)
for c,s in [(1,0),(0,1),(F(3,5),F(4,5)),(F(5,13),F(12,13))]:
    y=S.Matrix([[0,c-S.I*s],[c+S.I*s,0]])
    w=S.I*y*z
    ms=[z,y,w]
    assert all(A.conjugate().T==A and S.expand(A*A)==S.eye(2) for A in ms)
    assert all(ms[i]*ms[j]+ms[j]*ms[i]==S.zeros(2) for i in range(3) for j in range(i))
for v0minus,v0plus,v1minus,v1plus in product((F(4,5),F(9,5)), repeat=4):
    levels=[-(v0minus+v1minus)/2,(-v0minus+v1plus)/2,
            (v0plus-v1minus)/2,(v0plus+v1plus)/2]
    assert sum(e < -F(2,3) for e in levels)==1
# AP Bloch twists after tiling: ((2n+1) pi/M) M = pi mod 2pi;
# number of independent charged determinants is M^4 with odd parity.
for M in (3,9,15,21):
    assert all((F(2*n+1,M)*M)%2==1 for n in range(M))
    assert M**4%2==1
# Uniform Landau gap identity in phase variables (Laurent polynomial).
x,y=S.symbols('x y', nonzero=True)
co=lambda z:(z+1/z)/2
norm=co(x)**2+co(y)**2+co(x/y)**2
assert S.expand(norm-S.Rational(3,4)-(1+x*x+y*y)*(1+x**-2+y**-2)/4)==0
print("Exact projected Pauli algebra, uniform phase norm, 16 Wilson band corners, odd AP Bloch multiplicities pass.")
# Exact fundamental degree-one transition, including corner plaquette.
# Phases are in units of 2π/L². Charged link exponents are twice these.
for L in (3,4,5,6):
    Ux=lambda x,y: -L*y if x==L-1 else 0
    Uy=lambda x,y: x
    for x,y in product(range(L),repeat=2):
        P=Ux(x,y)+Uy((x+1)%L,y)-Ux(x,(y+1)%L)-Uy(x,y)
        assert P%(L**2)==1 and (2*P)%(L**2)==2
print("Exact fundamental flux 1 and adjoint charged flux 2 on every face, including boundary corners.")
