#!/usr/bin/env python3
"""Exact spin-color Fourier check for original Wilson singular-field example."""
import sympy as S
import json

I=S.I
Pauli=[S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1)]
Gamma=[S.kronecker_product(Pauli[1],S.eye(2))]+[S.kronecker_product(Pauli[0],x) for x in Pauli]
G0,G1,G2,G3=Gamma
C,s,q,m=S.symbols("c s q m", nonzero=True)
E=S.eye
r1=S.Matrix([[1,0,0],[0,C,-s],[0,s,C]])
r2=S.Matrix([[C,0,s],[0,1,0],[-s,0,C]])
cp=(q+1/q)/2
sp=(q-1/q)/(2*I)
r0=S.Matrix([[cp,-sp,0],[sp,cp,0],[0,0,1]])
kp=S.kronecker_product
zero=lambda M: all(S.simplify(x)==0 for x in M)
v=S.Matrix([1,I,0])
vc=S.Matrix([1,-I,0])
L=I*G1*G2
Pm=(E(4)-L)/2; Pp=(E(4)+L)/2
for i,x in enumerate(Gamma):
    assert x==x.conjugate().T and x*x==E(4)
    for j,y in enumerate(Gamma):
        assert x*y+y*x==(2*E(4) if i==j else S.zeros(4))
assert L==L.conjugate().T and L**2==E(4)
assert Pm.rank()==Pp.rank()==2
assert (G1+I*G2)*Pm==S.zeros(4) and (G1-I*G2)*Pp==S.zeros(4)
for vv,phase,proj in [(v,q,Pm),(vc,1/q,Pp)]:
    T=[phase*r0,r1,r2,E(3)]
    Tinv=[r0.T/phase,r1.T,r2.T,E(3)]
    assert zero(T[0]*vv-vv) and zero(Tinv[0]*vv-vv)
    V=kp(E(4),vv)*proj
    D=m*E(12)
    for a,b,g in zip(T,Tinv,Gamma):
        D+=kp(E(4),E(3)-(a+b)/2)+kp(g,(a-b)/2)
    assert V.rank()==2
    assert zero(D*V-(m+1-C)*V)
    assert zero(D.subs(m,C-1)*V)
    # Broken temporal transport (e.g. dropping antiperiodic momentum) does
    # not leave the spin-color matrix on the singular eigenspace.
    wrong=D-kp(E(4),E(3)-(T[0]+Tinv[0])/2)-kp(G0,(T[0]-Tinv[0])/2)
    wrong+=kp(E(4),E(3)-(r0+r0.T)/2)+kp(G0,(r0-r0.T)/2)
    assert not zero(wrong.subs(m,C-1)*V)

def qmul(a,b):
    a0,*u=a;b0,*v=b
    cross=S.Matrix(u).cross(S.Matrix(v))
    return [a0*b0-sum(x*y for x,y in zip(u,v))]+[a0*y+b0*x+w for x,y,w in zip(u,v,cross)]

def inv(a):
    return [a[0]]+[-x for x in a[1:]]

a,b,c,d=S.symbols("a b c d")
A=[a,b,0,0]; B=[c,0,d,0]
comm=qmul(qmul(qmul(A,B),inv(A)),inv(B))
G=S.groebner([a*a+b*b-1,c*c+d*d-1],a,c,b,d)
assert G.reduce(S.expand(comm[0]-(1-2*b*b*d*d)))[1]==0
# Leading order plaquette scaling at the prescribed m=-epsilon.
eps,as2=S.symbols("epsilon as2")
defect=2*b*b*d*d
assert S.expand(defect.subs({b*b:eps/2,d*d:eps/2})-eps**2/2)==0
assert S.expand(defect.subs({b*b:eps/2,d*d:as2})-eps*as2)==0
print(json.dumps({"two_anti_periodic_momenta":True, "spin_nullity_lower":4,
                  "symbolic_full_spin_color_fourier_identity":True,
                  "negative_temporal_transport_control":True,
                  "exact_fundamental_plaquette_formula":True,
                  "integrated_physical_sign_claim":False},sort_keys=True))
