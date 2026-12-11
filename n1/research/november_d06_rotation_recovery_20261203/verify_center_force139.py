"""Finite exact parity, three-cut and strict price checks, not a Wilson proof."""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as Q
from itertools import product
import sympy as S

here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
root=here.parents[2] if here.name==scope.name else here.parent/'r139_leads/replay_repo'
pins={
'center_quotient_covariant_transport.md':'cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9',
'electric_fsum_lead113.md':'1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b',
'electric_clover_candidate114.md':'b225da5a1794616ac3e306167d042ed2cbebcaf9',
'physical_tangent135.md':'5ce06f93e14920da28523e5bf823a72d3ac6d4fa',
'singlet138.md':'6d3cf21eeef72a772bed94a2976e079038d2b672',
'haar_force138.md':'021c5a80a4d02a007c302116d1c222a4220056b2',
'propagated_short137.md':'b4811570ede8878ce9fef37165e70deb24cce694',
'ward127.md':'b2632951aa62365ef79267b0f9095ae3464ac8be',
'n1/research/continuum_20261124/all_slab_majorana_transfer.md':'e43f6139774cd87ca54f764fa8f9705667c8726c',
'n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input/source_transfer_theorem.md':'75324f1cb1179284b54652d2eb2dc8f16e2087a5',
'n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md':'f2f17d338387bba7ef075c905fcffe116fae9151',
}
for name,h in pins.items():
    paths=[root/(name if '/' in name else scope/name),here/name]
    assert any((b:=p.read_bytes()) and sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h for p in paths if p.is_file()),name
delta=Q(1,16)
def jpr(c):
    if c>=delta:return Q(1)
    if c<=-delta:return Q(-1)
    z=c/delta
    return 3*z/2-z**3/2
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def norm2(a):return dot(a,a)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(c,a):return tuple(c*x for x in a)
def quat(t):
    r=norm2(t)
    return (Q(1-r,1+r),*(Q(2*x,1+r) for x in t))
qs=[quat(t) for t in ((0,0,0),(1,0,0),(0,2,0),(1,1,1),(2,0,-1),(-1,1,0),(1,2,3),(Q(1,10),0,0))]
pcheck=0
for a in qs:
    for z in [-1,1]:
        b=scale(z,a)
        assert norm2(a)==norm2(b)==1
        assert scale(jpr(a[0]),a[1:])==scale(jpr(b[0]),b[1:])
        if a[0]>=delta: assert scale(jpr(a[0]),a[1:])==a[1:]
        for t in [Q(1,9),Q(3,11),Q(-2,7)]:
            assert jpr(z*a[0])*z*t==jpr(a[0])*t
            pcheck+=1
# Actual geometry of four independently center-transformed clover leaves;
# even if independent signs at this fixed anchor are overinclusive, the
# termwise parity is exact for every admissible link-induced face sign.
clover=0
for pair in product(qs,repeat=2):
    F=add(scale(jpr(pair[0][0]),pair[0][1:]),scale(jpr(pair[1][0]),pair[1][1:]))
    for signs in product([-1,1],repeat=2):
        B=[scale(z,q) for z,q in zip(signs,pair)]
        G=add(scale(jpr(B[0][0]),B[0][1:]),scale(jpr(B[1][0]),B[1][1:]))
        assert F==G
        clover+=1

# Literal adjoint rotation and quotient formula; no divide by c at zero.
def cross(v):
    x,y,z=v
    return [[Q(0),-z,y],[z,Q(0),-x],[-y,x,Q(0)]]
def adj(u):
    c,*v=u;V=cross(v)
    return [[(c*c-norm2(v))*int(i==j)+2*v[i]*v[j]+2*c*V[i][j] for j in range(3)] for i in range(3)]
def aa(c):
    return 3/(2*delta)-c*c/(2*delta**3) if abs(c)<=delta else 1/abs(c)
def asym(R): return [[R[i][j]-R[j][i] for j in range(3)] for i in range(3)]
def vee(R): return (R[2][1],R[0][2],R[1][0])
quotient=0
for u,w in product(qs,repeat=2):
    R=adj(u);T=adj(w); c,*v=u;b,*z=w
    assert (sum(R[i][i] for i in range(3))+1)/4==c*c
    U,V=asym(R),asym(T)
    assert scale(aa(c)/4,vee(U))==scale(jpr(c),v)
    assert aa(c)*aa(b)*sum(U[i][j]*V[i][j] for i in range(3) for j in range(3))/32==jpr(c)*jpr(b)*dot(v,z)
    quotient+=1
# Noncommuting exact T=J* K J, distinct 0,s,2s transfer marks.
# The transformed coefficient is J M J*, not J^-1 M J.
transport=0; derivative=0
for u in range(1,5):
    J=S.Matrix([[u+2,1,0],[S.Rational(1,3),2,1],[0,0,u+1]])
    K=S.Matrix([[3,1,0],[1,4,1],[0,1,2]])
    T=J.T*K*J
    D=S.Matrix([[1,u,1],[u,-1,0],[1,0,2]])
    R=S.diag(0,u,0)
    Bbad=R*R
    assert T==T.T and T.det()>0
    for s in (1,2,3):
        N=2*s+3
        I=S.eye(3)
        marks=[I for _ in range(N)]
        marks[N-2*s-1]=D.T
        marks[N-s-1]=Bbad
        marks[N-1]=D
        lhs=I;rhs=I
        for m in marks:
            lhs=lhs*T*m
            rhs=rhs*K*J*m*J.T
        assert S.trace(lhs)==S.trace(rhs)==S.trace(T**(N-2*s)*D.T*T**s*Bbad*T**s*D)
        assert S.trace(lhs)>=0
        transport+=1
    # Native one-mode coherent derivative coefficient: psi barψ maps to
    # |0><0| and barψ psi to its negative; derivative is -db barψ psi.
    v=S.Integer(u+1);dv=S.Rational(3,7);b=S.Integer(u+2);db=S.Rational(-2,11);r=S.Rational(1,4)
    C=v*S.diag(b,r)
    tangent=dv*S.diag(b,r)+v*db*S.diag(1,0)
    J0=S.diag(S.sqrt(b),S.sqrt(r));JJ=S.sqrt(v)*J0
    rel=JJ.inv()*tangent/2*JJ.T.inv()
    assert S.simplify(rel-(dv/(2*v))*S.eye(2)-J0.inv()*(db*S.diag(1,0))/2*J0.T.inv())==S.zeros(2)
    derivative+=1

# Full charged intermediate, true ordered p_i and exact positive center form.
clock=0
q=S.Rational
for d in ([5,4,3,2],[7,6,4,2],[8,7,1,4]):
    vals=[x*x for x in d]
    T=S.diag(*vals); R=S.Matrix([[0,0,0,1],[0,0,2,0],[0,2,0,1],[1,0,1,0]])
    D=S.Matrix([[0,0,1,2],[0,0,-1,1],[1,-1,1,0],[2,1,0,-1]])
    # external neutral labels 0,1; the strict j subset is not replaced by p_j.
    for s in (1,2,3):
        N=2*s+5
        p=[q(vals[i]**N,vals[0]**N+vals[1]**N) for i in range(2)]
        for A,B in ((R,D),(D,R),(R,R)):
            i,j=0,1
            u=(A[:,j].T*T**s*B[:,i])[0]*q(1,(d[i]*d[j])**s)
            lhs=p[i]*u*u
            v=A.T*T**s*B[:,i]
            rhs=p[i]*q(vals[i],vals[j])**s*q(1,vals[i]**(2*s))*(v.T*v)[0]
            assert lhs<=rhs
            assert (v.T*v)[0]==(B[:,i].T*T**s*A*A.T*T**s*B[:,i])[0]
            clock+=1
# Endpoint-smallness alone cannot control rare mark on the output side.
N=500
vals=[Q(1),Q(99,100)**2,Q(98,100)**2]
p0=1/(1+vals[1]**N);p1=1-p0
# R only maps j=1 to the common charged m, D maps i=0 to m.
# Raw zero-clock endpoint thermal norm for R is p1, reverse mixed row ≈1
# for even a genuine separated (s=1) internal factor.
assert p1<Q(1,10000) and p0*(vals[2]**2/vals[1])>Q(9,10)
price=0
for h,W in product([Q(1,2),Q(1,10),Q(1,100),Q(1,1000)],[Q(1,2),Q(1,20),Q(1,200)]):
    assert h*W*W/(W*W+h*h)<=W/2
    price+=1
assert 4*Q(109845,64000)>2+Q(1696,1000000)
print(f'{len(pins)} immutable source pins; {pcheck} center force parity, {clover} clover parity, {quotient} exact adjoint quotient checks, {transport} exact three-cut sewings, {derivative} coherent derivative, {clock} ordered positive central prices, {price} strict pair guards; reverse endpoint-only countercontrol PASS')
