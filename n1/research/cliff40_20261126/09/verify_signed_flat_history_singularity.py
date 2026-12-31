"""Exact source-pinned finite controls; full physical singularity is analytic proof."""
from itertools import product
from fractions import Fraction as F
import sympy as s

# Actual 4D centered cell inversion and exact paired phase cancellation.
geometry=pairs=0
for Lp in [3,5,7]:
    h=(Lp-1)//2; R=list(product(range(-h,h+1),repeat=4)); N=Lp**4
    reps=[r for r in R if r>tuple(-x for x in r)]
    assert len(reps)==(N-1)//2 and len(reps)%2==0
    angles={(0,0,0,0):0}
    for j,r in enumerate(reps):
        sign=1 if j<len(reps)//2 else -1
        angles[r]=angles[tuple(-x for x in r)]=sign
        pairs+=1
    c=-F(1,N-1)
    assert sum((F(1) if not a else c) for a in angles.values())==0
    assert sum(angles.values())==0
    for n2 in [2,4]:
        n=Lp*n2
        for x in range(n):
            r=(x+h)%Lp-h; X=((x-r)//Lp)%n2
            xp=(-x)%n; rp=(xp+h)%Lp-h; Xp=((xp-rp)//Lp)%n2
            assert (Xp,rp)==((-X)%n2,-r)
            geometry+=1

# Actual quaternion twist and spin gamma algebra.
I=s.I; eye=s.eye(2); sig1=s.Matrix([[0,1],[1,0]])
sig2=s.Matrix([[0,-I],[I,0]]);sig3=s.diag(1,-1)
gm=[s.kronecker_product(sig3,eye)]+[-s.kronecker_product(sig2,a) for a in [sig1,sig2,sig3]]
g5=gm[0]*gm[1]*gm[2]*gm[3]
assert g5*g5==s.eye(4) and g5.trace()==0
assert all(g5*a+a*g5==s.zeros(4) for a in gm)
U=I*sig3
ad=lambda u:s.Matrix(3,3,lambda i,j:s.trace([sig1,sig2,sig3][i]*u*[sig1,sig2,sig3][j]*u.conjugate().T)/2)
assert ad(U)==s.diag(-1,-1,1)
assert (-ad(U))[:2,:2]==s.eye(2)

# Exact reduced invariant one-direction matrix, L=3,L'=5. Transverse
# constant normalized mode and phases depending on this direction reduce
# actual 4D averages to 1/sqrt(L) in this direction. One gamma0 spin copy,
# one complex charge eigenline; this is not a full-volume actual calendar proof.
L=3;Lp=5;n=5;nf=L*n
m=-s.Rational(1,10**6)
Tf=s.zeros(nf)
for j in range(nf): Tf[j,(j+1)%nf]=1
g0=s.diag(1,-1);g5s=-sig1
D=s.kronecker_product((m+1)*s.eye(nf),eye)-s.kronecker_product(Tf,(eye-g0)/2)-s.kronecker_product(Tf.T,(eye+g0)/2)
A=s.zeros(n,nf)
for X in range(n):
    for r in [-1,0,1]: A[X,(L*X+r)%nf]=1
Q=s.kronecker_product(A,eye) # actual Q0 = Q/sqrt(L)
M=D+Q.T*Q/L
D1=L*s.eye(2*n)-Q*M.inv()*Q.T
Ic=s.zeros(n)
for j in range(n):Ic[j,(-j)%n]=1
G5=s.kronecker_product(s.eye(n),g5s); P=s.kronecker_product(Ic,g5s)
assert D1.conjugate().T==G5*D1*G5 and D1*P==P*D1
v=s.kronecker_product(s.ones(n,1),s.Matrix([1,-1]))
assert D1*v==L*m/(1+m)*v
# parity plus basis, exactly span P=+ and positive chirality constant.
B=s.Matrix.hstack(*(P-s.eye(2*n)).nullspace())
assert B.cols==n and P*B==B
# Rational rotations near cancelling phase: cos θ=−1/4, tan(θ/2)=sqrt(5/3).
# Choose rational parameter with cos sufficiently close, exact opposite endpoint
# determinant signs verify genuine real singular between these two parameter values.
def det_plus(t):
    z=(1+I*t)/(1-I*t)
    z=s.expand_complex(z)
    a=s.Matrix([[1,z,z.conjugate(),z.conjugate(),z]]) # indices 0,+1,+2,-2,-1
    W=s.kronecker_product(a,eye)
    pin=W.conjugate().T*W/Lp
    H=G5*(D1+pin)
    assert (pin*P-P*pin).applyfunc(s.simplify)==s.zeros(2*n)
    assert (H.conjugate().T-H).applyfunc(s.simplify)==s.zeros(2*n)
    det=s.simplify((B.conjugate().T*H*B).det())
    assert det.is_real
    return det
d0=det_plus(s.Rational(0))
# rational approximation to sqrt(5/3) ~1.2909944487
d1=det_plus(s.Rational(12909944487,10**10))
assert d0*d1<0, (d0,d1)

arith=0
for d,a,b in product(map(F,['1/4','1','3','5']),map(F,['-2','0','1','4']),map(F,['-2','0','1','4'])):
    assert d*(a+b)**2 <= (1+d)*(a*a+d*b*b); arith+=1
print('PASS actual centered inversion',geometry,'inversion pairs',pairs,'spin/holonomy 7, exact reduced parity spectral-flow determinant sign 2, scalar Schur',arith)
