"""Exact finite spin/color identities and rational constant checks.
The cubical index and Coulomb-gauge theorems are not tested here.
"""
import sympy as sp
from fractions import Fraction as Q
from itertools import combinations,product
I=sp.I
g=(sp.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
   sp.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
   sp.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
   sp.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]))
sigs=(sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-I],[I,0]]),sp.diag(1,-1))
star=lambda x:x.conjugate().T
MM=sp.zeros(4); NN=sp.zeros(4); MN=sp.zeros(4)
for i,j in combinations(range(4),2):
    for s,t in product((-1,1),repeat=2):
        M=g[i]*g[j]; N=t*g[i]-s*g[j]
        MM+=M*star(M)/4; NN+=N*star(N)/4; MN+=M*star(N)/4
assert MM.applyfunc(sp.expand)==6*sp.eye(4) and NN.applyfunc(sp.expand)==12*sp.eye(4) and MN.applyfunc(sp.expand)==sp.zeros(4)
print("PASS exact joint 24-input native Clifford row Gram (6,12,0).")
for chir,sl in ((1,slice(0,2)),(-1,slice(2,4))):
    coeff=[]; pair_axes=[]
    for ij,kl in [((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]:
        B=(g[ij[0]]*g[ij[1]])[sl,sl]
        C=(g[kl[0]]*g[kl[1]])[sl,sl]
        axes=[a for a in range(3) if B==I*sigs[a] or B==-I*sigs[a]]
        assert len(axes)==1
        assert (C==B)!=(C==-B)
        pair_axes.append(axes[0])
        coeff.append(1 if C==B else -1)
    assert sorted(pair_axes)==[0,1,2]
    # The signs specify one appropriate Hodge projection on that Weyl space:
    # *01=23, *02=-13, *03=12.
    signs=[coeff[i]*[1,-1,1][i] for i in range(3)]
    assert len(set(signs))==1
    print(f"PASS Weyl sign {chir:+}: Hodge sign {signs[0]:+}, all 3 Pauli axes.")
def swap(n):
    return sp.Matrix(n*n,n*n,lambda x,y:int(x//n==y%n and x%n==y//n))
J=[sp.Matrix(3,3,lambda b,c:-I*sp.LeviCivita(a,b,c)) for a in range(3)]
assert sum((sp.kronecker_product(s,s) for s in sigs),sp.zeros(4))==2*swap(2)-sp.eye(4)
omega=sp.Matrix(9,1,lambda x,y:int(x//3==x%3))
assert sum((sp.kronecker_product(j,j) for j in J),sp.zeros(9))==swap(3)-omega*omega.T
print("PASS exact spin and color swap identities (physical 2×3 coefficient spaces).")
# For each square corner, i-first and j-first paths run opposite cyclic directions.
corners=[(0,0),(1,0),(1,1),(0,1)]
for i,(x,y) in enumerate(corners):
    s=1-2*x; t=1-2*y
    a=corners.index((1-x,y))
    b=corners.index((x,1-y))
    di=1 if a==(i+1)%4 else -1
    dj=1 if b==(i+1)%4 else -1
    assert di==-dj and di==s*t
print("PASS four actual face quadrants: i-first minus j-first = st (R²−R^-²).")
# Rational upper bounds on the constants, not decimal sampling.
b=Q(1,240); ell=Q(9999,10000); ep=Q(1,60)
assert ell**2 <= 1-b*b
assert 1/(16*ell**2*(1+ell)) < Q(".0315")
assert b/2<=Q(".0021") and 24*b==Q(".1")
assert 6*Q(".0021")==Q(".0126") and 4*Q(".0315")==Q(".126")
assert 6*ep/(4*(1-b)) < Q(".0252")
assert 108*ep**2 < (Q(".274")-Q(".1"))**2
assert 1-Q(".274") > Q(".85")**2
assert 1/Q("1.85")**2 < Q(".293")
assert Q(".0252")+Q("1.0586")*Q(".0126") < Q(".039")
assert Q("1.0586")*Q(".126")+12*Q(".293") < Q("3.65")
assert Q("1.415")**2>2 and Q("2.4495")**2>6
assert (6*Q("1.415")+Q("3.65")*Q(".3"))/Q(".961") < 10
assert (4*ep+Q("3.65")*6*ep**2)/Q(".961") < Q(".08")
# Machin pi identity, using lower alternating truncation for atan(1/5)
# and upper truncation for atan(1/239). All bounds rational.
def at(x,n):
    return sum(((-1)**k*x**(2*k+1)/Q(2*k+1) for k in range(n)),Q(0))
pi_lo=16*at(Q(1,5),8)-4*at(Q(1,239),3)
assert pi_lo>Q("3.1415")
assert 10*Q("2.4495")/(8*pi_lo)+Q(".08")/4 < Q(".996")
assert Q(".961")*Q(".004")*8000>28
assert 9*pi_lo*pi_lo/5 > Q(27,4)
print("PASS exact rational 27/4 threshold margins, one-chirality e²<=8000||D w||².")
assert Q(99,100)*3/(Q(22,7)**2)*Q(168,25)>2+Q(1,64)
print("PASS rational hot-face exponent margin >2+1/64.")
