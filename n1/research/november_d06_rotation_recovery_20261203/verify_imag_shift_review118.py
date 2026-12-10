"""Independent finite checks of complex relative Cholesky ratios.
Exact rational/complex matrices, no approximation/model-specific inference."""
from itertools import product,combinations
import sympy as S
I=S.I
N=3; n=1<<N
eye=S.eye(n); E=S.eye(N)
masks=list(range(n))
ix=[[j for j in range(N) if m>>j&1] for m in masks]
c=[]
for j in range(N):
    b=S.zeros(n)
    for m in masks:
        if m>>j&1: b[m^(1<<j),m]=(-1)**((m&((1<<j)-1)).bit_count())
    c.append(b)
cd=[b.T for b in c]
def ext(Q):
    W=S.zeros(n)
    for m,t in product(masks,repeat=2):
        if len(ix[m])==len(ix[t]): W[m,t]= Q.extract(ix[m],ix[t]).det() if m else 1
    return W
def dg(H): return sum([H[j,k]*cd[j]*c[k] for j,k in product(range(N), repeat=2)],S.zeros(n))
def pair(A): return sum([A[j,k]*c[j]*c[k]/2 for j,k in product(range(N),repeat=2)],S.zeros(n))
def exprel(P): return eye + P   # N=3 => any square of annihilator pair is zero
def eq(A,B): assert all(S.simplify(a-b)==0 for a,b in zip(A,B))

Q0=S.Matrix([[2,0,1],[0,1,0],[1,0,3]])/3
Qs=S.Matrix([[1,I,0],[1,-I,1],[0,1,1]])/7
A0=S.Matrix([[0,1,-1],[-1,0,2],[1,-2,0]])/3
As=S.Matrix([[0,I,2],[-I,0,1],[-2,-1,0]])/11
z=S.symbols('z')
# triangular coherent J(u) with complex bilinear A(u), algebraic analytic Q(u)
L0=exprel(pair(A0)); L0i=exprel(-pair(A0))
Q=Q0+z*Qs; L=exprel(pair(A0+z*As))
T0=ext(Q0)
J0=L0*T0; K0=T0.inv()*L0i
Jz=L*ext(Q)
Jdot=S.simplify(Jz.diff(z).subs(z,0))
# exact left and right logarithmic forms; local pair conjugations
right=ext(Q0.inv())*pair(As)*T0+dg(Q0.inv()*Qs)
left=pair(As)+L0*dg(Qs*Q0.inv())*L0i
eq(K0*Jdot,right); eq(Jdot*K0,left)
# Nonunitary complex continuation! inverse is not adjoint. Check transformed
# c and c^dagger independently, respecting c† array indices.
for j in range(N):
    eq(L0*c[j]*L0i,c[j])
    eq(L0*cd[j]*L0i,cd[j]+sum([A0[k,j]*c[k] for k in range(N)],S.zeros(n)))
    eq(T0.inv()*c[j]*T0,sum([Q0[j,k]*c[k] for k in range(N)],S.zeros(n)))
    for k in range(N):
        eq((K0*c[j]*J0)*(K0*cd[k]*J0)+(K0*cd[k]*J0)*(K0*c[j]*J0),int(j==k)*eye)
# Check finite ratios by distinct left/right factorizations; a noncommuting example
# where it is insufficient to derive one order from the other by replacing with adjoint.
Q1=Q.subs(z,S.Rational(1,5)); A1=A0+As/5
L1=exprel(pair(A1)); L1i=exprel(-pair(A1)); J1=L1*ext(Q1)
R=J0.inv()*J1
W=J1*J0.inv()
eq(R,ext(Q0.inv())*exprel(pair(A1-A0))*ext(Q1))
M=Q1*Q0.inv(); D=M.inv(); XM=ext(M)
eq(W,exprel(pair(A1-A0))*L0*XM*L0i)
for j in range(N):
    eq(XM*c[j]*XM.inv(),sum([D[j,k]*c[k] for k in range(N)],S.zeros(n)))
eq(XM*L0*XM.inv(),exprel(pair(D.T*A0*D)))
eq(W,exprel(pair(A1-D.T*A0*D))*XM)
eq(A0-D.T*A0*D,(E-D.T)*A0*D+A0*(E-D))
eq(R.inv(),J1.inv()*J0); eq(W.inv(),J0*J1.inv())
assert any(S.simplify(a-b)!=0 for a,b in zip(R,W))

# Two overlapping actual SU2 plaquettes; exact conjugating negative orientation via
# inverse, rather than treating adjoint as anti-holomorphic continuation.
s1=S.Matrix([[0,1],[1,0]]); s2=S.Matrix([[0,-I],[I,0]]); s3=S.diag(1,-1)
u=[S.eye(2),I*s1,I*s2,I*s3,(3*S.eye(2)+4*I*s2)/5]
for x in u: eq(x*x.H,S.eye(2))
g=[I*s1,I*s2,I*s3,I*s1,I*s2]
labels=[(0,1),(1,1),(2,-1),(3,-1)]
labels2=[(1,-1),(0,1),(4,1),(2,-1)]
# expansion of complexified rotations exp(i z t G)U to order two, inversion
# uses the order reversal U^-1 exp(-i z t G). No conjugation of z.
ts=[S.Rational(j+1,7) for j in range(5)]
def mul(P,Q):
    return [sum([P[j]*Q[k-j] for j in range(k+1)],S.zeros(2)) for k in range(3)]
def coef(e,d,phase):
    v=phase*ts[e]*g[e]
    if d==1: return [u[e],v*u[e],v*v*u[e]/2]
    ui=u[e].inv();return [ui,-ui*v,ui*v*v/2]
for labels in [labels, labels2]:
    vals=[]
    for ph in [1,I]:
        F=[S.eye(2),S.zeros(2),S.zeros(2)]
        for e,d in labels: F=mul(F,coef(e,d,ph))
        vals.append([S.simplify(x.trace()) for x in F])
    assert all(x.is_real for x in vals[0])
    assert vals[1]==[vals[0][0],I*vals[0][1],-vals[0][2]]
print("PASS: exact complex 3-mode CAR left/right relative derivatives, nilpotent pair conjugation and all four noncommuting ratios; actual overlapping SU2 Wilson trace imaginary first/quadratic order.")
