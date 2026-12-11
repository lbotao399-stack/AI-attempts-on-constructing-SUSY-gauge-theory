"""Independent exact checks of two-endpoint Haar signs and native placement (not a Wilson estimate)."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib
import sympy as S
pins={
'spectral_all_even_addendum.md':'b6cce2845664b5493c3b97946ff854266d9617ca',
'multitime_gauge_candidate.md':'22e2a91398944731008a761bcea767467f2c8df2',
'lift_mgf_candidate.md':'e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4',
'diagonal_tangent133.md':'3107243a7e4332a9d8fe53f532a48e708c14ee72',
'physical_tangent135.md':'5ce06f93e14920da28523e5bf823a72d3ac6d4fa',
'singlet138.md':'6d3cf21eeef72a772bed94a2976e079038d2b672',
'haar_force138.md':'021c5a80a4d02a007c302116d1c222a4220056b2',
'flip117.md':'2f262908c32852321d5754cd941755124641bc73',
'ward140.md':'3bcc2a211f47a39b62a4946e71ddddb34c22a4e6',
'center_force139.md':'1f3cf7977edfb10b4c7945e0c593eaf563a58fca',
'local_center_decoder_six_addendum.md':'53ddfa58f3a6b9f34b19417ddf257e09ac2eb2ff',
'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96'}
here=Path(__file__).resolve().parent
for f,want in pins.items():
    roots=(here, here.parent/'r140_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203')
    roots+=tuple(here.parent/('r'+str(n)+'_research') for n in (104,105,107,133))
    p=next(r/f for r in roots if (r/f).exists())
    b=p.read_bytes(); assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==want,p
def mul(a,b):
    r,x,y,z=a;s,u,v,w=b
    return (r*s-x*u-y*v-z*w,r*u+s*x+y*w-z*v,r*v+s*y+z*u-x*w,r*w+s*z+x*v-y*u)
def star(a):return (a[0], *[-c for c in a[1:]])
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def unit(t):
    s=dot(t,t); return (F(1-s,1+s),*[F(2*x,1+s) for x in t])
U=[unit(t) for t in [(1,2,-1),(2,-1,3),(0,-1,1),(3,2,1)]]
assert all(dot(q,q)==1 for q in U)
Q=[(0,*[F(int(i==k),2) for i in range(3)]) for k in range(3)]
def der(u,q,left):return mul(q,u) if left else mul(u,q)
signs=0
for u,v,q,left in product(U,U,Q,(0,1)):
    du,dv=der(u,q,left),der(v,q,left); c=dot(u,v)
    assert dot(du,v)==-dot(u,dv)
    assert dot(du,dv)==c/4
    assert dot(der(du,q,left),v)==-c/4
    signs+=1
# Verify exact anticommutator of clocks under normalized X=Y*Y,T=YY*, with a NONnormal Y.
Y=S.Matrix([[0,0,3],[2,0,0],[0,5,0]])
X=Y.T*Y;T=Y*Y.T; A=S.Matrix([[2,1,3],[1,2,5],[3,5,7]])
positions=0
for i,j in product(range(3),repeat=2):
    e=S.eye(3); ei,ej=e[:,i],e[:,j]; l,m=X[i,i],X[j,j]; I,J=Y*ei/S.sqrt(l),Y*ej/S.sqrt(m)
    c=(l+m)/(2*S.sqrt(l*m)); assert (J.T*((T*Y*A*Y.T+Y*A*Y.T*T)/2)*I)[0]/(l*m)==c*A[j,i]; positions+=1
# Generate exact noncommuting C traces; integral over S1 is zero Fourier coefficient.
z,w,t=S.symbols('z w t',nonzero=True)
def gen(p,x): return S.expand(x*S.diff(p,x)) # 1/i times Haar generator, constant two-derivative sign on both sides.
def ct(p,*variables):
    p=S.expand(p)
    for x in variables:p=p.coeff(x,0)
    return p
def kk(v):return 3+v+1/v
A=S.Matrix([[1+z,z**-1],[z+z**-1,2-z]])
B=S.Matrix([[w**-1,w],[1+w,2*w**-1]])
ad=A.applyfunc(lambda p:gen(p,z)); bd=B.applyfunc(lambda p:gen(p,w))
shared=0
for adjacent in (0,1):
    K=kk(w/z) if adjacent else 1
    L,R=kk(z),kk(w); W=L*K*R
    Hess=K*gen(gen(K,z),w)-gen(K,z)*gen(K,w)
    for i,j in product(range(2),repeat=2):
        f=(A*B)[i,j]; lhs=ct((ad*bd)[i,j]*W,z,w)
        g=gen(gen(W,z),w)
        assert lhs==ct(f*g,z,w)
        assert S.cancel(W*g-gen(W,z)*gen(W,w)-L**2*R**2*Hess)==0
        shared+=1
    assert (S.expand(Hess)!=0) == bool(adjacent)
# Conditional Pfaffian sign, moving contact around a noncommuting finite trace, including odd bad shortcut.
A=S.Matrix([[0,2,-1,4],[-2,0,3,1],[1,-3,0,2],[-4,-1,-2,0]])
M=S.Matrix([[0,1,3,-1],[-1,0,-2,1],[-3,2,0,-2],[1,-1,2,0]])
def pf(a):return a[0,1]*a[2,3]-a[0,2]*a[1,3]+a[0,3]*a[1,2]
assert S.diff(pf(A+t*M),t).subs(t,0)/pf(A)==(A.inv()*M).trace()/2
D=S.Matrix([[7,1,0,-1],[-2,8,1,0],[0,0,5,1],[1,0,-1,4]])
H=S.Matrix([[0,0,2,1],[0,0,0,3],[-1,0,0,0],[2,1,0,0]])
P=S.diag(1,1,0,0);Ds=D+H;G=D.inv()
assert (D*H-H*D)!=S.zeros(4) and (P*H).trace()==0 and G*D==S.eye(4)
assert (G*(P-Ds*P*Ds)).trace()==(G*(P-H*P*H)).trace()-(P*(D+2*H)).trace()
assert (G*(P-H*P*H)).trace()!=(G*P).trace()
# Regroup electric longitudinal cut forces and both copies of c, no average-vs-sum shift.
b=S.symbols('b',nonzero=True); cm,cp=S.symbols('cm cp')
u=S.Matrix(S.symbols('u:3'));v=S.Matrix(S.symbols('v:3'))
cut=(u.dot(u)+v.dot(v)-3*b*(cp+cm)/4)/(8*b)
other=u.dot(v)/(4*b)-3*(cp+cm)/32
assert S.expand(cut+other-(u+v).dot(u+v)/(8*b)+3*(cp+cm)/16)==0
# Positive-lag stencil for both oriented transitions: independent eigenbasis normalization p_j=p_i q^N.
q=S.symbols('q',positive=True); checks=0
for N,s,k in [(24,2,3),(36,8,1),(40,3,12)]:
    C=lambda n:q**n+q**(N-n)
    assert S.expand(C(s)-2*C(s+k)+C(s+2*k)-(1-q**k)**2*(q**s+q**(N-s-2*k)))==0
    checks+=1
print(f'{len(pins)} source pins; {signs} matched left/right quaternion endpoint derivatives; {positions} directed half-clock placements; {shared} exact noncommuting Fourier IBP entries at two separations; PF and contact cyclic sign, Casimir/Haar coefficient, {checks} oriented thermal stencils: PASS')
# Independent exact rational-thermal-arc dyadic norm comparison; z=1-q~h for tested z≤1/4.
# Small-z, including z=N^-3, tests the normally missed 1-q^N and last grid scale.
bands=far=0
for N in (128,190,256,510):
 for L in (2,4,7):
  ls=[]; l=L
  while 4*l<=N:ls.append(l);l*=2
  assert N/8<ls[-1]<=N/4
  for W in (F(1,2*N),F(1,N),F(4,N),F(1,16)):
   assert sum(min(F(1,l),W*W*l) for l in ls)<=4*W
   for z in (F(1,N**3),F(1,9*N),F(1,N),F(2,N),F(8,N),F(1,32),F(1,16),F(1,8),F(1,4)):
    q=1-z
    weights=[min(F(1,l),W*W*l) for l in ls]
    scalar=sum(w*(1-q**l)**2*(q**l+q**(N-3*l)) for l,w in zip(ls,weights))
    target=min(z,W*W/z)*(1-q**N)
    assert 0<scalar<16*target
    if z*L<=F(3,4):
        assert scalar>target/1024,(N,L,W,z)
        bands+=1
    else:far+=1
print(f'{bands} two-sided finite-N dyadic rational checks (including z=N^-3); {far} tail-only comparisons; all calendar lengths and sums PASS')
