"""Exact sourced stress response for a two-site adjoint Wilson bond."""
import sympy as S
from math import gcd

I=S.I
p=[S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1)]
g=[S.kronecker_product(p[0],S.eye(2))]+[S.kronecker_product(p[1],a) for a in p]
C=g[0]*g[2]
spin=S.kronecker_product(C,S.eye(3))
assert C.T==-C and all(C*a==-a.T*C for a in g)
def qmat(q): return q[0]*S.eye(2)+I*sum((a*b for a,b in zip(q[1:],p)),S.zeros(2))
def ad(q):
    U=qmat(q); assert U*U.conjugate().T==S.eye(2)
    return S.Matrix(3,3,lambda a,b:S.expand(S.trace(p[a]*U*p[b]*U.conjugate().T)/2))
O=ad((S.Rational(3,5),0,S.Rational(4,5),0))
assert O.T*O==S.eye(3) and O.det()==1
clover_q=(S.Rational(12,13),S.Rational(5,13),0,0)
F=S.Matrix([clover_q[1]/4,0,0]) # one based leaf, three identity leaves
F2=O.T*F
def χ(F,blade,idx):
    return S.kronecker_product(blade[idx,:],F.T)
# Two overlapping current rows at the same bond/base support. They retain
# separate full color rotation and the forward projector on the split row.
j=χ(F,g[0]*g[1],0)
k=χ(F,g[0]*g[1],2)
jf=χ(F,g[0]*g[1]*(S.eye(4)-g[1]),0)
kf=χ(F2,g[0]*g[1],2)

def pf(A):
    A=S.MutableDenseMatrix(A); n=A.rows
    out=S.Integer(1)
    for i in range(0,n,2):
        j=next((s for s in range(i+1,n) if A[i,s]),None)
        if j is None:return S.Integer(0)
        if j!=i+1:
            A.row_swap(j,i+1); A.col_swap(j,i+1); out=-out
        q=A[i,i+1]; out*=q
        for k0 in range(i+2,n):
            for l in range(k0+1,n):
                A[k0,l]+=(A[i,l]*A[i+1,k0]-A[i,k0]*A[i+1,l])/q
                A[l,k0]=-A[k0,l]
    return out
def at(s):
    m=S.Rational(5,2)
    A=(m+s)*spin
    D=(m+2*s)*spin
    B=-(1+s)*spin*S.kronecker_product(S.eye(4)-g[1],O)/2
    return A,B,D
J=j.row_join(jf)
L=k.row_join(kf)
def direct(s):
    A,B,D=at(s); K=S.BlockMatrix([[A,B],[-B.T,D]]).as_explicit()
    assert K.T==-K
    # Saddle with two external rows; use literal complementary Pfaffians
    # of the native 24-generator Wilson footprint, including singular s.
    val=0
    for i0 in range(24):
        for i1 in range(i0+1,24):
            c=(J[i0]*L[i1]-J[i1]*L[i0])
            if c:
                keep=[i for i in range(24) if i not in (i0,i1)]
                val+=(-1)**(i0+i1)*c*pf(K.extract(keep,keep))
    return val
def blocked(s):
    A,B,D=at(s); r=D.inv()
    a=A+B*r*B.T
    x=J[:,:12]+J[:,12:]*r*B.T
    y=L[:,:12]+L[:,12:]*r*B.T
    return pf(D)*pf(a)*((x*a.inv()*y.T)[0]+(J[:,12:]*r*L[:,12:].T)[0])
# Exact polynomial degree <=11 for two external source coefficients.
points=[(S.Integer(s),direct(S.Integer(s))) for s in range(-1,11)]
assert all(val==blocked(s) for s,val in points)
t=S.symbols('t')
v=S.interpolate(points,t)
# A symbolic derivative from the independently blocked identity.
A,B,D=at(t)
r=D.inv()
a=A+B*r*B.T
x=J[:,:12]+J[:,12:]*r*B.T
y=L[:,:12]+L[:,12:]*r*B.T
# Determinant prefactor here is offdiag nilpotent (two Wilson projectors).
pfD=pf(D)
pfA=pf(a.applyfunc(S.cancel))
mix=(x*a.inv()*y.T)[0]
contact=(J[:,12:]*r*L[:,12:].T)[0]
fact=S.cancel(pfD*pfA)
assert S.simplify(fact*(mix+contact)-v)==0
assert v.subs(t,S.Rational(-5,4))==direct(S.Rational(-5,4)) # singular fast D
stress=S.diff(v,t).subs(t,0)
omitting=S.simplify(S.diff(fact*mix,t).subs(t,0))
assert stress!=omitting
# Pure gauge scalar stress multiplies both terms by exp(s*gauge); verify
# first derivative of the full normalized-over-nothing source correlator.
gauge=-(1-clover_q[0])
assert S.simplify(S.diff((1+t*gauge)*v,t).subs(t,0)-stress-gauge*v.subs(t,0))==0
print("12 exact full-Wilson vs blocked source evaluations; one singular-fast chart")
print("Coincident stress and two-current coefficient:",stress)
print("Omitting pure fast current contact changes derivative by:",S.simplify(stress-omitting))
print("Gauge scalar stress contribution:",S.simplify(gauge*v.subs(t,0)))
# Independent mixed stress variation with an explicit h*k seagull.
h,k=S.symbols('h k')
d=7+2*h+3*k+5*h*k
D=d*S.Matrix([[0,1],[-1,0]])
at0={h:0,k:0}
R=D.inv()
R0=R.subs(at0)
first_h=D.diff(h).subs(at0)
first_k=D.diff(k).subs(at0)
sea=D.diff(h,k).subs(at0)
form=S.trace(R0*sea-R0*first_k*R0*first_h)/2
assert S.diff(S.log(pf(D)),h,k).subs(at0)==form==S.Rational(29,49)
assert S.diff(pf(D),h,k).subs(at0)==5
# Stress-dependent source row and kernel contacts are different terms,
# and the scalar answer remains a polynomial at a zero of d.
Jf=S.Matrix([[1+4*h,0]]); Kf=S.Matrix([[0,1]])
f=(Jf*R*Kf.T)[0]
assert S.diff(f,h).subs(at0)==-S.Rational(26,49)
assert S.simplify(pf(D)*f)==-1-4*h
print("Exact two-stress seagull, Pfaffian ring term, and moving-source contact passed.")
