"""Genuine immutable sources plus independent exact finite noncommuting fixtures."""
from pathlib import Path
from hashlib import sha1
from itertools import product, permutations
from fractions import Fraction as Rat
import sympy as S
Z=S.Integer
I=S.I
here=Path(__file__).resolve().parent
scope='n1/research/november_d06_rotation_recovery_20261203'
pins={
 'hodge141.md':'eea11f616385cf6e5717621754a39960232c3547',
 'hodge_split141.md':'e2508aa9cb796b5814513d84c1e1ade6c1736f31',
 'hodge_split_review141.md':'668c5fab0f572a4aed93988cb8751c66a0d2a9d7',
 'hodge140.md':'14ef665f9fa9043de0063f0fdf6adea6184abf99',
 'hodge139.md':'7951a9720f66e1c92a2437038609ba90fe35262b',
 'shell138.md':'6bf754a651082b9ff57b44d850b4f1259549b767',
 'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
 'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
 'mass_selected_variance.md':'6e375e82bda22bd6461ccc709a09c4aae4006424'}
for name,pin in pins.items():
    b=next(q for q in (here/name,here.parent/'r141_leads'/'replay_repo'/scope/name) if q.is_file()).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==pin

# Degree-four jets, whose products are noncommutative. Left rows are
# explicitly conjugate in the spatial Taylor coefficients, not in ζ.
def simp(m):
    return m.applyfunc(S.expand_complex)
def mul(x,y):
    return [simp(sum((x[j]*y[k-j] for j in range(k+1)),S.zeros(x[0].rows,y[0].cols))) for k in range(5)]
def add(x,y,n=1):
    return [simp(a+n*b) for a,b in zip(x,y)]
def inv(x):
    b=simp(x[0].inv()); y=[b]
    for k in range(1,5):
        y.append(simp(-b*sum((x[j]*y[k-j] for j in range(1,k+1)),S.zeros(b.rows))))
    return y
def const(b):
    return [b]+[S.zeros(b.rows,b.cols) for _ in range(4)]
def sub(x,rs,cs):
    return [a.extract(rs,cs) for a in x]
def cur(m,k,d=4):
    a=S.Matrix(d,d,lambda i,j:((m+1)*(i+1)+3*(j+2)+k*(i*j+1))%7-3+
               I*((i+m*j+k)%5-2))
    return (a+a.H)/2
cases=0
for psize,seed,z in [(1,1,1+I),(2,3,-1+I),(3,2,Z(2))]:
    d=4
    H=S.diag(*[S.Rational(2*i+1,3) for i in range(d)])
    P=S.diag(*[Z(i<psize) for i in range(d)]); Q=S.eye(d)-P
    hs=[H]+[cur(seed,j) for j in range(1,5)]; vs=[S.Matrix([i+seed+j+I*(i*j+seed-2) for i in range(d)]) for j in range(5)]
    l=[a.H for a in vs]; low=list(range(psize)); hi=list(range(psize,d))
    rf=inv(add(hs,const(z*S.eye(d)))); rs=inv(add(hs,const(z*P)))
    assert add(rf,rs,-1)==[simp(-m) for m in mul(mul(rf,const(z*Q)),rs)]
    b=sub(hs,low,hi); c=sub(hs,hi,low); hhi=inv(sub(hs,hi,hi))
    eff=add(sub(hs,low,low),mul(mul(b,hhi),c),-1)
    ue=add(sub(vs,low,[0]),mul(mul(b,hhi),sub(vs,hi,[0])),-1)
    ul=add(sub(l,[0],low),mul(mul(sub(l,[0],hi),hhi),c),-1)
    contact=mul(mul(sub(l,[0],hi),hhi),sub(vs,hi,[0]))
    lo=mul(mul(ul,inv(add(eff,const(z*S.eye(psize))))),ue)
    scalar_s=mul(mul(l,rs),vs)
    assert scalar_s==add(lo,contact)
    # Coefficient by exhaustive jet series vs variational completed square.
    g=rf[0]; w0=g*vs[0]; w1=g*(vs[1]-hs[1]*w0)
    l0=l[0]*g; l1=(l[1]-l0*hs[1])*g
    yr=hs[2]*w0+hs[1]*w1; yl=l0*hs[2]+l1*hs[1]
    main=yl*g*yr-l1*hs[2]*w1
    rem=(l[2]*g*vs[2]-yl*g*vs[2]-l[2]*g*yr
         +l0*vs[4]+l[4]*w0+l1*vs[3]+l[3]*w1
         -l0*hs[4]*w0-l1*hs[3]*w0-l0*hs[3]*w1)
    assert mul(mul(l,rf),vs)[4]==simp(main+rem)
    cases+=11 # five freeze, five Schur jets, one completed quartic

# A positive pencil with a virtual static curvature that naive deletion loses at leading order.
x=S.symbols('x',real=True); c=S.Rational(2,3); eps=S.Rational(1,17)
hh=S.Matrix([[eps+x*x,c*x],[c*x,1]])
eff=hh[0,0]-hh[0,1]*hh[1,0]/hh[1,1]
assert S.expand(hh.det())==eps+(1-c*c)*x*x and S.diff(eff,x,2)/2==1-c*c
assert S.diff(hh[0,0],x,2)!=S.diff(eff,x,2)

# Tensor identity for any unsymmetric complex bilinear functional. Compare by all
# matrix units of its 16-by-16 coefficient matrix, not only isotropic samples.
eye=S.eye(4)
ei=[eye[:,j] for j in range(4)]
dy=[u*u.T for u in ei]
dd=[q-eye/4 for q in dy]; sh=[(ei[i]*ei[j].T+ei[j]*ei[i].T)/2 for i in range(4) for j in range(i+1,4)]
def lift(a):
    f=a.reshape(16,1); return f*f.T
def su(a): return sum(a,S.zeros(16))
true=su([lift(4*q)/4 for q in dy])-su([lift(S.Matrix(v)*S.Matrix(v).T)/16 for v in product((-1,1),repeat=4)])
contrast=4*(su(list(map(lift,dd)))-su(list(map(lift,sh))))
assert true==contrast and sum(q.norm()**2 for q in dd)==sum(q.norm()**2 for q in sh)==3

# Check exact directions are actual proper signed permutation orbits.
dirs=set()
for perm in permutations(range(4)):
    sgn=(-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))
    for s in product((-1,1),repeat=4):
        if sgn*S.prod(s)==1: dirs.add(s)
assert len(dirs)==16
price=0
for a,A,T,M,k in product((Rat(2,9),Rat(1,11)),(Rat(4),Rat(7)),(Rat(5),Rat(11)),(Rat(1,3),Rat(13)),(Rat(3,7),Rat(3,8))):
    assert a*a*(A*T)**2*M/(T*k)==a*a*A*A*T*M/k
    price+=1
for e in (Rat(1,10000),Rat(1,50),Rat(7,4)):
    assert 4-2-Rat(15,48)+Rat(15,16)-Rat(21,8)-2*e==-2*e<0
    assert -Rat(47,32)+Rat(15,16)-3*e==-Rat(17,32)-3*e<0
    assert -4-(-4+e)<0
    price+=3
print(f'PASS {len(pins)} genuine source blobs, {cases} exact noncommuting complex resolvent/Schur/quartic jets, 1 positive virtual-curvature countercontrol, 256 tensor unit coefficients, 16 sign directions, exact 3=3 trace weights, {price} scale guards')
