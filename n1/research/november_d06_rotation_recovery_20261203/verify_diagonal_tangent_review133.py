"""Independent exact coefficient and noncommutative CAR checks of R133.
No stochastic or uniform low-band conclusion from these finite fixtures.
"""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from pathlib import Path
from hashlib import sha1
import sympy as S
here=Path(__file__).resolve().parent
pins={
'electric_clover_candidate114.md':('r114_research','b225da5a1794616ac3e306167d042ed2cbebcaf9'),
'flip117.md':('r117_research','2f262908c32852321d5754cd941755124641bc73'),
'fermion_stress116.md':('r116_research','9e596893d82c9b2b042393efe0a6ad689a0c2fde'),
'ward127.md':('r127_research','b2632951aa62365ef79267b0f9095ae3464ac8be'),
'trace_dtn_row115.md':('r115_research','0e5afed52383c7bb131400646c97d3fc6a538cfc'),
'native_stress_candidate111.md':('r111_research','4bdf72ddcc85b10cab6873270fa63bec573754a5')
}
def blob(b):return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for name,(folder,h) in pins.items():
 assert any(p.is_file() and blob(p.read_bytes())==h for p in (here/name,here.parent/folder/name)),name
# This source was moved/edited in the live tree. Replay the historical
# immutable Wilson E14 text under its authentic repository-relative path.
pname=Path('n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md')
E14='c0622959cf28b586e86b71bf18abdea4ca146998'
repo=here.parents[2]
paths=[repo/pname,here.parent/'r133_leads'/'historical'/pname,
       here.parent/'r132_leads'/'historical'/pname,
       repo.parent/'historical'/pname]
assert any(p.is_file() and blob(p.read_bytes())==E14 for p in paths)
rng=Random(133519)
# SU2 quaternions: two temporal cuts, two edges adjacent to basepoint for
# one spatial direction. Later left derivative on outgoing, right on
# incoming; T_a is the imaginary unit quaternion divided by 2.
def qm(a,b):
 w,x,y,z=a;v,X,Y,Z=b
 return(w*v-x*X-y*Y-z*Z,w*X+x*v+y*Z-z*Y,w*Y-x*Z+y*v+z*X,w*Z+x*Y-y*X+z*v)
def qi(a):return (a[0],-a[1],-a[2],-a[3])
unit=(1,0,0,0); zero=(0,0,0,0)
pool=[unit]+[tuple(int(i==j) for i in range(4)) for j in range(1,4)]+[tuple(F(x,2) for x in v) for v in product((-1,1),repeat=4)]
Ta=[tuple(F(int(i==j),2) for i in range(4)) for j in range(1,4)]
assert all(qm(q,qi(q))==unit for q in pool)
clover=0
for _ in range(135):
 beta=F(rng.randrange(1,37),rng.randrange(1,8))
 e=[rng.choice(pool) for _ in range(6)] # past,same,future for 2 distinct edges
 early=(e[0],e[3]); middle=(e[1],e[4]); late=(e[2],e[5])
 ratio=[]; qker=[]; tr=[]
 for g,h in [(early,middle),(middle,late)]:
  pout=qm(h[0],qi(g[0])); pin=qm(qi(g[1]),h[1])
  t=[pout[0],pin[0]]
  tr.append(sum(t))
  D=[]
  for T in Ta:
   dtout=qm(qm(T,h[0]),qi(g[0]))[0]
   dtin=qm(qm(qi(g[1]),h[1]),T)[0]
   assert dtout==qm(T,pout)[0] and dtin==qm(T,pin)[0]
   d2out=qm(qm(qm(T,T),h[0]),qi(g[0]))[0]
   d2in=qm(qm(qi(g[1]),h[1]),qm(T,T))[0]
   assert d2out==-t[0]/4 and d2in==-t[1]/4
   D.append(dtout+dtin)
  # sum P² K/K, independently derived by differentiating two factors
  q=beta*sum(-F(3,4)*v for v in t)+beta**2*sum(d*d for d in D)
  assert beta/4*sum(d*d for d in D)==q/(4*beta)+F(3,16)*sum(t)
  ratio.append([-d for d in D])
  qker.append(q)
 # full clover sum, electric diagonal is one-half building block
 direct=beta/8*sum((x+y)**2 for x,y in zip(*ratio))
 opposite=beta/4*sum(x*y for x,y in zip(*ratio))
 derived=(qker[0]+qker[1])/(8*beta)+F(3,32)*sum(tr)+opposite
 assert direct==derived
 clover+=1
# Actual periodic spatial endpoints and lower/upper half-time averaging;
# verify weight roster in finite nonconstant profiles (not all f constant).
geom=0
for N in (4,6):
 pts=list(product(range(N),repeat=3))
 fs={x:F(rng.randrange(-4,5),rng.randrange(1,6)) for x in pts}
 def at(x,i,k):return tuple((v+(k if a==i else 0))%N for a,v in enumerate(x))
 for i in range(3):
  t={x:F(rng.randrange(-9,10),10) for x in pts}
  own=sum(fs[x]*(t[x]+t[at(x,i,-1)]) for x in pts)
  b=sum((fs[x]+fs[at(x,i,1)])/2*t[x] for x in pts)
  assert own==2*b
  assert -F(3,8)*own==-F(3,4)*b
  assert F(3,32)*own==F(3,16)*b
  geom+=len(pts)
# Intrinsic pair factor tests. Choose square eigenvalues to represent the
# half-step intrinsically over rationals. No numerical logs needed:
# (sinh h/h)*[(log li-log lj)/(li-lj)] = (li+lj)/(2 li lj).
# Multiplying by Xdot gives exactly c_h Xdot / sqrt(li*lj).
spectral=0
for i in (F(1,5),F(1,2),F(3,4),F(2),F(7,3),F(4)):
 for j in (F(1,7),F(1,3),F(3,4),F(2),F(5,2),F(3)):
  li=i*i;lj=j*j;half=i*j;ch=(li+lj)/(2*half)
  sh2=ch*ch-1
  for beta in (F(1,2),F(4),F(13)):
   for _ in range(4):
    q,b,c=[F(rng.randrange(-9,10),rng.randrange(1,5)) for z in range(3)]
    # evaluate direct R114 placements with actual temporal shifts
    e=((li+lj)*q/(4*beta)+c)/half*ch
    # trace path at lower cut, averaged previous/current/next
    ratio=li/lj
    trace=F(3,32)*(ratio+2+1/ratio)*b-F(3,4)*b
    direct=e+trace
    Xdot=(li+lj)*q/(4*beta)-F(3,16)*(li+lj)*b+c
    form=(li+lj)/(2*li*lj)*Xdot+F(3,4)*sh2*b
    assert direct==form==ch*ch*q/(2*beta)+ch*c/half+(F(3,8)*ch*ch-F(3,4))*b
    spectral+=1
# Noncommuting full Fock Gaussian fixture. Use the actual native polynomial
# structure L det B Γ(r B^-1)L*, with no occupation truncation.
R=S.Rational
Nmode=3; dim=2**Nmode
states=list(range(dim))
def annih(i):
 M=S.zeros(dim)
 for st in states:
  if (st>>i)&1:
   M[st^(1<<i),st]=(-1)**((st&((1<<i)-1)).bit_count())
 return M
cs=[annih(i) for i in range(Nmode)]
ds=[a.T for a in cs]
Num=S.diag(*[v.bit_count() for v in states])
I=S.eye(dim)
assert all(cs[i]*ds[j]+ds[j]*cs[i]==int(i==j)*I for i in range(Nmode) for j in range(Nmode))
def sec(G):
 out=S.zeros(dim)
 for i in states:
  ii=[q for q in range(Nmode) if (i>>q)&1]
  for j in states:
   jj=[q for q in range(Nmode) if (j>>q)&1]
   if len(ii)==len(jj):out[i,j]=G.extract(ii,jj).det() if ii else 1
 return out
def gauss(B,A,r):
 pair=-sum((A[i,j]*(cs[i]*cs[j]) for i in range(Nmode) for j in range(Nmode)),S.zeros(dim))/(2*r)
 # Three modes: an annihilator pair squared is identically zero.
 assert pair**2==S.zeros(dim)
 L=I+pair
 return (L*B.det()*sec(r*B.inv())*L.conjugate().T).applyfunc(S.expand)
def assert_zero(M):assert all(S.expand(v)==0 for v in M)
fixtures=0
for t in range(15):
 B=S.Matrix([[3,rng.randrange(-1,2),rng.randrange(-1,2)],[0,4,rng.randrange(-1,2)],[0,0,5]])
 B=B+B.T
 B=B/8
 A=S.zeros(Nmode)
 for i in range(Nmode):
  for j in range(i+1,Nmode):
   A[i,j]=R(rng.randrange(-4,5),9)+S.I*R(rng.randrange(-4,5),9)
   if i==0 and j==1 and A[i,j]==0:A[i,j]=R(1,7)
   A[j,i]=-A[i,j]
 r=R(t+2,t+7)
 C=gauss(B,A,r)
 Phi=sum((c*C*d+d*C*c for c,d in zip(cs,ds)),S.zeros(dim))
 D=(Phi*C.inv(method="DM")).applyfunc(S.expand)
 assert_zero(D*C-C*D)
 assert_zero(D-D.conjugate().T)
 assert S.simplify(D[0,0]-r*S.trace(B.inv()))==0
 # actual occupation rescaling of the full finite Gaussian
 q=R(t+3,t+2); G=S.diag(*[q**v.bit_count() for v in states])
 Cnew=gauss(B,A,r*q*q)
 assert_zero(Cnew-G*C*G)
 top=S.eye(dim)[:,dim-1]
 assert any(S.expand(v)!=0 for v in (Num*C-C*Num)*top)
 # A nonzero slope of the hopping tangent would force [n,C²]=0.
 assert any(S.expand(v)!=0 for v in Num*C*C-C*C*Num)
 for c in (R(1),R(-2),R(5,3)):
  assert any(S.expand(v)!=0 for v in Phi-(c*(Num*C+C*Num)/2+D[0,0]*C))
 fixtures+=1
# One changed spatial link native B-walk deficit and AP sign; anchor
# enumeration avoids enumerating all spatial starts indiscriminately.
steps=tuple((i,sg) for i in range(3) for sg in (-1,1))
walks=0
for N in (4,6,8):
 for n in (2,4,6):
  if n==6 and N!=4:continue
  total=0;anchored=0;positive=0
  for word in product(steps,repeat=n):
   pos=[(0,0,0)]
   for i,sg in word:pos.append(tuple(v+(sg if j==i else 0) for j,v in enumerate(pos[-1])))
   if any(v%N for v in pos[-1]):continue
   seam=(-1)**(sum(v//N for v in pos[-1])%2)
   # changed edge from 0 to e0, direction 0. Determine start that
   # makes any directed occurrence this particular stored edge.
   starts=set()
   for t,(i,sg) in enumerate(word):
    if i==0:
     tail=(0,0,0) if sg==1 else (1,0,0)
     starts.add(tuple((v-w)%N for v,w in zip(tail,pos[t])))
   for start in starts:
    count=0
    for t,(i,sg) in enumerate(word):
     if i==0:
      tail=tuple((v+w)%N for v,w in zip(start,pos[t]))
      if tail==((0,0,0) if sg==1 else (1,0,0)):count+=1
    assert count>0
    anchored+=1
    # trace Ad V=-1 when count odd; otherwise identity trace 3.
    deficit=seam*(4 if count%2 else 0)
    if n<N:assert deficit>=0
    total+=deficit
    if deficit>0:positive+=1
  assert anchored<=2*n*6**(n-1)
  if n==4 and N>4:assert total>=8 and positive>0
  walks+=anchored
print(f'PASS 7 authentic source pins, {clover} rational noncommuting two-cut clover Hessian checks, {geom} periodic Haar/repeated-face profile incidences, {spectral} exact intrinsic pair coefficients, {fixtures} complete noncommuting native Gaussian CAR fixtures, {walks} AP anchored Wilson B-walk defect records.')
