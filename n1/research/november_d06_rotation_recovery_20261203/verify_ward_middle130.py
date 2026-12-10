"""R130: actual original Ward spatial-current roster and surviving cubic zero mode.
Integer weak-field jets are jets of rational SU(2) links, not arbitrary plaquettes.
"""
from pathlib import Path
import hashlib, runpy
from fractions import Fraction as F
from itertools import product
import numpy as np
HERE=Path(__file__).resolve().parent
PINS={'ward_link_eom129.md':'3aa553bd9eeb47eeb166b3c7ba95a1879f79b658','ward_gauge128.md':'55de38e35ac8f1ea633fcd4afc45dbee282cc203','verify_ward_gauge128.py':'bd2af36d12bebcb266c65fd0fe70966890f16180','gauge_complete117.md':'2a6604dd1f7e613df28337978b9809bd6a825990','mixed_gauge117.md':'04984430350652e782844d89fe668e04fc3ed27d','sandwich117.md':'e91501096e72978cbbaed5c09857360d7c7a5d45','trace_dtn_row115.md':'0e5afed52383c7bb131400646c97d3fc6a538cfc','clock_cumulative_review126.md':'da0333109066c57a6cc59b244048b36f0c1c8354'}
def locate(name):
 opts=[HERE/name]+[HERE.parent/f'r{k}_research'/name for k in (129,128,126,117,115)]
 return next(p for p in opts if p.exists())
for name,sha in PINS.items():
 p=locate(name); b=p.read_bytes();actual=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
 if sha is not None:assert actual==sha,(name,actual)
# Original noncommuting exact rational four-axis fixture, as used in R128/R129.
z=runpy.run_path(str(locate('verify_ward_gauge128.py')))
# R129 explicit spatial J without T^g (original stress already paid R117),
# reconstruct its temporal and magnetic parts using actual clover/shift fields.
for name in ('D','sites','f','A','B','FC','T','zero','add','sub','sc','dot','at'):
 globals()[name]=z[name]
rows=0; repeated=0
for nu in D:
 for i in D:
  if i==nu:continue
  TA=T(A[nu,i],i); TAm=T(A[nu,i],i,-1); TF=T(FC[nu,i],i)
  ep=f[nu,i];em=T(ep,nu,-1)
  for x in sites:
   L=sc(F(1,4),sub(add(TA[x],TAm[x]),sc(2,A[nu,i][x])))
   grouped=add(A[nu,i][x],sc(F(1,4),sub(TA[x],TAm[x])))
   assert sub(TF[x],L)==grouped
   assert A[nu,i][x]==sc(F(1,2),add(ep[x],em[x]))
   assert B[nu,i][x]==sc(F(1,2),sub(ep[x],em[x]))
   bm=zero; bs=zero
   for k in D:
    bs=add(bs,B[k,i][x])
    if k!=nu:bm=add(bm,B[k,i][x])
   j0=dot(sub(TF[x],L),bs)
   j1=dot(grouped,bm)+F(1,4)*(dot(ep[x],ep[x])-dot(em[x],em[x]))+F(1,4)*dot(sub(TA[x],TAm[x]),B[nu,i][x])
   assert j0==j1;rows+=1
   assert (at(x,i),i)!=(x,i) and (at(x,i,-1),i)!=(x,i);repeated+=1
# Exact temporal diagonal reduction, including all nonlinear clover averages.
diag=0; variances=0
for nu in D:
 norm=lambda a:dot(a,a)
 avm=lambda field,i,x: (field[x]+field[at(x,i,-1)])/2
 avp=lambda field,i,x: (field[x]+field[at(x,i)])/2
 raw={(i,j):{x:norm(f[i,j][x]) for x in sites} for i,j in product(D,repeat=2)}
 v={}; u={}
 for i,j in product(D,repeat=2):
  ffm=T(f[i,j],i,-1); AAm=T(A[i,j],j,-1); ffT=T(f[i,j],nu)
  d1={x:norm(sub(f[i,j][x],ffm[x])) for x in sites}
  v[i,j]={x:(avm(d1,j,x)+norm(sub(A[i,j][x],AAm[x])))/4 for x in sites}
  u[i,j]={x:norm(sub(f[i,j][x],ffT[x])) for x in sites}
  avg={x:avm(raw[i,j],i,x) for x in sites}
  for x in sites:
   assert norm(FC[i,j][x])==avm(avg,j,x)-v[i,j][x];variances+=1
 mag=[(i,j) for i in D for j in D if i<j and i!=nu and j!=nu]
 sp=[i for i in D if i!=nu]
 tg={x:(sum(norm(FC[nu,i][x]) for i in sp)-sum(norm(FC[i,j][x]) for i,j in mag))/2 for x in sites}
 J={x:F(0) for x in sites}
 for i in D:
  ta=T(A[nu,i],nu); tf=T(f[nu,i],nu)
  for x in sites:J[x]-=dot(ta[x],f[nu,i][x])
 for i,j in product(D,repeat=2):
  ft=T(f[i,j],nu)
  for x in sites:J[x]+=dot(f[i,j][x],ft[x])/4
 sm={x:F(0) for x in sites}; vr={x:F(0) for x in sites}
 # 1/2 electric [A_tau+ A_i- A_tau- -I] f², 1/2 magnetic A_tau+ [I-A_j-A_i-] f².
 for i in sp:
  avg={x:avm(raw[nu,i],nu,x) for x in sites}; avg2={x:avm(avg,i,x) for x in sites}
  for x in sites:
   sm[x]+=(avp(avg2,nu,x)-raw[nu,i][x])/2
   vr[x]-=avp(v[nu,i],nu,x)/2
 for i,j in mag:
  avg={x:avm(raw[i,j],i,x) for x in sites}; avg2={x:avm(avg,j,x) for x in sites}
  diff={x:raw[i,j][x]-avg2[x] for x in sites}
  for x in sites:
   sm[x]+=avp(diff,nu,x)/2
   vr[x]+=avp(v[i,j],nu,x)/2-u[i,j][x]/4
 for x in sites:
  assert avp(tg,nu,x)+J[x]==sm[x]+vr[x];diag+=1
# Extra derivative weights at rational physical-band model parameters.
for i,j,k in product(range(1,10),range(1,10),range(1,10)):
 w=F(i,19);h=F(j,13);H=h+F(k,7);K=w*w/(w*w+h*h)
 assert K*h**4<=w*w*H*H
# Genuine degree-three zero Fourier coefficient of C. These are exact degree-2
# jets of unit rational quaternions; all cubic coefficients below have a bound
# < 2^30 at each multiplication, hence int64 arithmetic is exact.
def weak_fixture(N,marks,check_table=False):
 sites=list(product(range(N),repeat=4));ix={x:i for i,x in enumerate(sites)}; D=range(4);nu=0
 def at(x,k,s=1):return tuple((v+s)%N if j==k else v for j,v in enumerate(x))
 shifts={(i,s):np.array([ix[at(x,i,s)] for x in sites]) for i in D for s in (-1,1)}
 def mul(a,b):
  assert np.max(np.abs(a))<2**14 and np.max(np.abs(b))<2**14
  c=np.zeros_like(a)
  for i in range(3):
   for j in range(3-i):
    av=a[:,i,1:];bv=b[:,j,1:]
    c[:,i+j,0]+=a[:,i,0]*b[:,j,0]-np.sum(av*bv,axis=1)
    c[:,i+j,1:]+=a[:,i,0,None]*bv+b[:,j,0,None]*av+np.cross(av,bv)
  return c
 def inv(a):return a*np.array([1,-1,-1,-1])
 U=np.zeros((4,len(sites),3,4),dtype=np.int64);U[:,:,0,0]=1
 for x,r,v in marks:
  v=np.array(v,dtype=np.int64)
  U[r,ix[x],1,1:]=2*v;U[r,ix[x],2,0]=-2*(v@v)
  # U(t)=(1-t²|v|²,2tv)/(1+t²|v|²); inverse is quaternion conjugate.
 for u in U:
  uu=mul(u,inv(u));assert np.all(uu[:,0,0]==1);uu[:,0,0]=0;assert not np.any(uu)
 def T(Fld,i,s=1):
  z=shifts[i,s];u=U[i] if s==1 else inv(U[i,z]);return mul(mul(u,Fld[z]),inv(u))
 f={};A2={}
 for i,j in product(D,repeat=2):
  p=mul(mul(mul(U[i],U[j,shifts[i,1]]),inv(U[i,shifts[j,1]])),inv(U[j]));p[:,:,0]=0
  f[i,j]=p;A2[i,j]=p+T(p,i,-1)
 assert all(not np.any(f[i,j]+f[j,i]) for i,j in product(D,repeat=2))
 def d(Fld,i):return T(Fld,i)-Fld
 def comm(Fld,i,s,j,t):return T(T(Fld,j,t),i,s)-T(T(Fld,i,s),j,t)
 def cub(a,b):return np.sum(a[:,1,1:]*b[:,2,1:]+a[:,2,1:]*b[:,1,1:],axis=1)
 S2=np.zeros(len(sites),dtype=np.int64);C2=np.zeros_like(S2);Div=np.zeros_like(S2)
 for k,r in product(D,repeat=2):
  fr=f[k,r]; bcal=d(f[nu,r],k)+d(f[r,k],nu)+d(f[k,nu],r)
  c2=bcal+T(bcal,nu,-1)+comm(f[nu,r],k,1,nu,-1)+comm(f[nu,k],nu,-1,r,1)
  val=cub(fr,d(A2[nu,r],k));S2+=val;C2+=cub(fr,c2)
  if check_table:
   want=np.zeros(len(sites),dtype=np.int64)
   if (k,r)==(3,1):want[ix[(0,0,0,1)]]=8
   assert np.array_equal(want,val)
  q=cub(fr,T(fr,nu));Div+=q-q[shifts[nu,-1]]
 # Quaternion scalar product =4 dot, A2=2A and c2=2c.
 # C (actual) = 2*C2, S (actual)=2*S2; C=2S−(1/2)Delta q.
 assert np.array_equal(2*C2,4*S2-2*Div)
 assert abs(int(C2.sum()))<2**30
 return int(2*C2.sum())
marks=[((0,1,0,1),3,(0,0,1)),((1,0,0,1),1,(0,1,0)),((0,0,0,1),0,(1,0,0))]
for N in (4,6):
 assert weak_fixture(N,marks,True)==32
 for eps in product((0,1),repeat=4):
  reflected=[]
  for x,r,v in marks:
   yy=[(-a)%N if eps[i] else a for i,a in enumerate(x)]
   if eps[r]:yy[r]=(yy[r]-1)%N;v=tuple(-a for a in v)
   reflected.append((tuple(yy),r,v))
  assert weak_fixture(N,reflected)==(-32 if eps[0] else 32)
# Source-product normal ordering at both sides of arbitrary noncommuting C, J.
# These rational matrices model the algebra only, not the Wilson covariance.
rng=np.random.default_rng(120130)
for _ in range(40):
 # D_L and D_R are arbitrary raw operators; far anchors commute tensorially.
 J=np.array([[F(2),F(1)],[F(0),F(1)]],dtype=object);C=J@J.T
 Ji=np.array([[F(1,2),F(-1,2)],[F(0),F(1)]],dtype=object)
 L=np.array(rng.integers(-3,4,(2,2)),dtype=object);R=np.array(rng.integers(-3,4,(2,2)),dtype=object)
 M=np.diag([F(2),F(-3)]).astype(object)
 S=L@M@C@R;V=S@Ji.T@Ji
 a=Ji@V@J; ax=Ji@L@M@J;bx=J.T@R@Ji.T
 assert np.array_equal(a,Ji@S@Ji.T) and np.array_equal(a,ax@bx)
print(f'PASS {rows} literal original Ward current splittings; {repeated} shifted-edge distinctness; {diag} temporal diagonal decompositions, {variances} transported Jensen identities, 729 extra-weight guards; 34 actual SU(2) weak-field jet/axis parity tests; 40 exact relative two-sided placement identities.')
