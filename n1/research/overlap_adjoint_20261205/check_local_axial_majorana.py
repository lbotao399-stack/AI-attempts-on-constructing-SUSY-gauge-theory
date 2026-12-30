"""Local Majorana GW Ward coefficient test, rational saturated GW and actual AP flat/near-flat donor.
Positive exponent 1/2 lambda^T C D lambda. No division by full Pf in saturated case.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict
import math, sys, itertools
import numpy as np

def tr(a):return sum(a[i][i] for i in range(len(a)))
def T(a):return list(map(list,zip(*a)))
def mm(a,b):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def add(a,b):return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def scale(x,a):return [[x*y for y in r] for r in a]
def diag(x):return [[F(x[i]) if i==j else F(0) for j in range(len(x))] for i in range(len(x))]
def comm(a,b):return add(mm(a,b),scale(-1,mm(b,a)))
def bitlist(m):return [i for i in range(m.bit_length()) if m>>i&1]
def sign(a,b):return (-1)**sum(i>j for i in bitlist(a) for j in bitlist(b))
def wedge(p,q):
 r=defaultdict(F)
 for a,x in p.items():
  for b,y in q.items():
   if not a&b:r[a|b]+=x*y*sign(a,b)
 return {m:c for m,c in r.items() if c}
def combine(p,q): 
 r=defaultdict(F,p)
 for m,c in q.items():r[m]+=c
 return {m:c for m,c in r.items() if c}
def quad(A):return {1<<i|1<<j:A[i][j] for i,j in combinations(range(len(A)),2) if A[i][j]}
def expA(A):
 z={0:F(1)}
 for k,c in quad(A).items():z=wedge(z,{0:F(1),k:c})
 return z
def deriv(W,B):
 r={}
 for j in bitlist(W):
  ids=bitlist(W); a=ids.index(j)
  term={0:F(1)}
  for k in ids[:a]:term=wedge(term,{1<<k:F(1)})
  term=wedge(term,{1<<k:B[j][k] for k in range(len(B)) if B[j][k]})
  for k in ids[a+1:]:term=wedge(term,{1<<k:F(1)})
  r=combine(r,term)
 return r
def coeff(E,W,n):return wedge(E,W).get((1<<n)-1,F(0))
def sourcecoef(E,n):
 full=(1<<n)-1
 return {w:(-1)**(w.bit_count()*(w.bit_count()-1)//2)*sign(w,full^w)*E.get(full^w,F(0)) for w in range(1<<n)}
def source_direct(E,n):
 # Combined exterior order eta_0,...,eta_{n-1},lambda_0,...,lambda_{n-1}.
 R={m<<n:c for m,c in E.items()}
 for i in range(n):R=wedge(R,{0:F(1),1<<i|1<<(n+i):F(1)})
 full=(1<<n)-1
 return {w:R.get(w|(full<<n),F(0)) for w in range(1<<n)}
def transform(p,Tm):
 r={}
 for w,c in p.items():
  if not c:continue
  q={0:c}
  for i in bitlist(w):q=wedge(q,{1<<j:Tm[i][j] for j in range(len(Tm)) if Tm[i][j]})
  r=combine(r,q)
 return r
def real_block_projector(kind):
 n=8
 G=diag([1]*4+[-1]*4)
 P=[[F(0)]*n for _ in range(n)]
 if kind in ('mixed2','mixed4'):
  # Real quaternionic paired projector; rational cross chirality.
  for j in range(2):
   v=[F(0)]*n;v[j]=F(3,5);v[4+j]=F(4,5)
   P=add(P,[[x*y for y in v] for x in v])
 if kind=='mixed4':
  for j in range(2,4):P[j][j]=1
 # Same-chirality rotation across sites, preserving C and Gamma.
 R=diag([1]*n)
 for start in (0,4):
  for j in range(2):
   i=start+j;k=i+2
   R[i][i]=R[k][k]=F(5,13);R[i][k]=F(-12,13);R[k][i]=F(12,13)
 P=mm(mm(R,P),T(R))
 S=add(scale(2,P),scale(-1,diag([1]*n)))
 D=scale(F(1,2),add(diag([1]*n),mm(G,S)))
 C=[[F(0)]*n for _ in range(n)]
 for i in range(n):C[i][i^1]=F((-1 if i<4 else 1)*(1 if i%2==0 else -1))
 return D,C,G,S
def exact():
 n=8;I=diag([1]*n); count=0
 for model in ('mixed2','mixed4','zero'):
  D,C,G,S=real_block_projector(model);A=mm(C,D);G1=mm(G,add(I,scale(-1,D)))
  assert add(mm(G,D),mm(D,G))==scale(2,mm(mm(D,G),D));assert T(A)==scale(-1,A)
  E=expA(A);J=sourcecoef(E,n);nu=tr(G1);assert J==source_direct(E,n)
  for f in ([1]*n,[2,2,-3,-3,2,2,-3,-3],[1,1,0,0,1,1,0,0]):
   Fp=diag(f);B=mm(Fp,G1);L=add(mm(T(B),A),mm(A,B));rhs=mm(mm(mm(C,add(I,scale(-2,D))),G),comm(Fp,D))
   assert L==rhs and T(L)==scale(-1,L);assert tr(B)==sum(F(f[i])*G1[i][i] for i in range(n))
   # Finite change of variables: exact determinant multiplying the whole source polynomial.
   Tm=add(I,scale(F(1,7),B));det=transform({(1<<n)-1:F(1)},Tm).get((1<<n)-1,F(0));assert det
   Ap=mm(mm(T(Tm),A),Tm);Jp=source_direct(expA(Ap),n);Jpt=transform(Jp,T(Tm))
   for w,c in J.items():assert Jpt.get(w,F(0))==det*c
   # Test every exterior insertion, including vanishing and saturated terms,
   # and every coefficient of ordered external eta polynomial.
   dJall=defaultdict(F)
   for v,c in J.items():
    if c:
     for w,x in deriv(v,T(B)).items():dJall[w]+=c*x
   for w in range(1<<n):
    lhs=coeff(E,deriv(w,B),n)+coeff(E,wedge({w:F(1)},quad(L)),n)
    assert lhs==tr(B)*coeff(E,{w:F(1)},n),(model,w)
    # Coefficient of eta^w in source-transformation derivative is the signed λ variation.
    # Independent determinant minors from eta_i -> sum_j B_{ji} eta_j, equivalent to deriv(w,B).
    dJ=dJall[w]
    expected=(-1)**(w.bit_count()*(w.bit_count()-1)//2)*coeff(E,deriv(w,B),n)
    assert dJ==expected
    count+=2
  zero=[w for w in range(1<<n) if J[w]]
  print('rational',model,'index',nu,'Pf',J[0],'minimum saturated degree',min(w.bit_count() for w in zero),'nonzero coefficients',len(zero))
 print('PASS exact infinitesimal coefficient checks',count,'plus 2304 finite congruence and 768 direct source-order comparisons')
def donor_setup(shape):
 # Exact literal half-overlap spin convention of measure_and_chiral.md and
 # previous physical gauge pilot. Periodic fundamental links, AP all fermion seams.
 S=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])
 I2=np.eye(2,dtype=complex)
 gs=np.array([[[0,0,0,-1j],[0,0,-1j,0],[0,1j,0,0],[1j,0,0,0]],[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],[[0,0,-1j,0],[0,0,0,1j],[1j,0,0,0],[0,-1j,0,0]],[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]],complex)
 chir=np.diag([1,1,-1,-1]);spinJ=np.array([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]])
 sites=list(itertools.product(*(range(n) for n in shape)));idx={x:i for i,x in enumerate(sites)}
 n=12*len(sites);I=np.eye(n,dtype=complex);G=np.kron(np.eye(len(sites)),np.kron(chir,np.eye(3)));C=-np.kron(np.eye(len(sites)),np.kron(spinJ@chir,np.eye(3)))
 keys=[(x,mu) for x in sites for mu in range(4)]
 def nb(x,mu,sg=1):
  y=list(x);y[mu]=(y[mu]+sg)%shape[mu];return tuple(y)
 def dag(x):return x.conj().T
 def rand(rng,step):
  a=rng.normal(size=3);a/=np.linalg.norm(a);t=rng.uniform(-step,step)
  return np.cos(t)*I2+1j*np.sin(t)*np.einsum('a,aij->ij',a,S)
 def adj(u):
  r=np.einsum('aij,bji->ab',S,u@S@dag(u))/2
  assert np.max(abs(r.imag))<2e-12
  return r.real
 def pf(A):
  a=np.array(A,copy=True);ans=1.+0j
  for k in range(0,len(a),2):
   p=k+1+np.argmax(abs(a[k,k+1:]));z=a[k,p]
   if abs(z)<1e-25:return 0j
   if p!=k+1:
    a[[k+1,p],:]=a[[p,k+1],:];a[:,[k+1,p]]=a[:,[p,k+1]];ans=-ans
   z=a[k,k+1];ans*=z
   b=a[k,k+2:].copy();c=a[k+1,k+2:].copy();a[k+2:,k+2:]+=(np.outer(c,b)-np.outer(b,c))/z
  return ans
 def build(U):
  h0=3*I.copy()
  for mu in range(4):
   forward=(gs[mu]-np.eye(4))/2;back=(-gs[mu]-np.eye(4))/2
   for x in sites:
    i=12*idx[x];j=12*idx[nb(x,mu)];seam=-1 if x[mu]==shape[mu]-1 else 1
    r=adj(U[x,mu])
    h0[i:i+12,j:j+12]+=seam*np.kron(forward,r)
    h0[j:j+12,i:i+12]+=seam*np.kron(back,r.T)
  H=G.diagonal()[:,None]*h0;assert np.max(abs(H-dag(H)))<1e-11
  ev,Q=np.linalg.eigh(H);gap=float(min(abs(ev)));assert gap>1/np.sqrt(2)-1e-10
  D=(I+G.diagonal()[:,None]*((Q*np.sign(ev))@dag(Q)))/2
  gw=float(np.max(abs(G.diagonal()[:,None]*D+D*G.diagonal()[None,:]-2*(D*G.diagonal()[None,:])@D)))
  skew=float(np.max(abs(C@D+(C@D).T)));assert max(gw,skew)<1e-10
  return D,gap,gw,skew,int(-np.sign(ev).sum()/2)
 def max_chord(U):
  return max(np.linalg.norm(I2-U[x,mu]@U[nb(x,mu),nu]@dag(U[nb(x,nu),mu])@dag(U[x,nu]),'fro')/np.sqrt(2)
             for x in sites for mu,nu in combinations(range(4),2))
 return build,rand,sites,keys,I2,S,pf,C,G,I,max_chord
def actual():
 shape_arg=next((sys.argv[i+1] for i,x in enumerate(sys.argv) if x=='--shape'),'2,2,2,2')
 shape=tuple(map(int,shape_arg.split(',')));assert len(shape)==4 and all(n>=2 and n%2==0 for n in shape)
 build,rand,sites,keys,I2,S,pf,C,G,I,max_chord=donor_setup(shape);print('actual donor shape',shape)
 rng=np.random.default_rng(918)
 cases={'near_flat':{key:rand(rng,0.0005) for key in keys},'flat_AP_cancel':{key:np.cos(np.pi/(2*shape[key[1]]))*I2+1j*np.sin(np.pi/(2*shape[key[1]]))*S[2] for key in keys}}
 for name,U in cases.items():
  chord=max_chord(U);assert chord<1/240  # strict interior; collar convolution has positive density.
  D,hgap,gw,skew,nu=build(U);A=C@D;B0=G@(I-D)
  q=np.trace(B0.reshape(len(sites),12,len(sites),12),axis1=1,axis2=3).diagonal()
  eps=np.array([1+((sum(x)+x[0])%3)-1.2 for x in sites]);Fp=np.diag(np.repeat(eps,12));B=Fp@B0;L=B.T@A+A@B;L2=C@(I-2*D)@G@(Fp@D-D@Fp)
  assert np.max(abs(L-L2))<2e-12
  assert abs(np.trace(B)-sum(eps*q))<2e-12
  if '--density-only' in sys.argv:
   print('actual','density-only',name,'shape',shape,'Hgap',hgap,'index',nu,'max|q_x|',max(abs(q)),'maxPlaquetteChord',chord,'max local formula residual',np.max(abs(L-L2)),flush=True)
   continue
  # Source coefficient checks in a null-aligned orthonormal basis. In singular case, no full Pf inverse.
  _,sv,Vh=np.linalg.svd(D);Q=Vh.conj().T[:,np.argsort(sv)];z=int(sum(sv<1e-9));AA=Q.T@A@Q;BB=Q.conj().T@B@Q
  if z:
   residual=max(np.max(abs(AA[:z,:])),np.max(abs(AA[:,:z])))
   assert residual<2e-12
   AA[:z,:]=0;AA[:,:z]=0  # enforce analytically known flat zero mode block to avoid roundoff;
   # compare true transformed L before enforcing zero block.
   LL=BB.T@AA+AA@BB;assert np.max(abs(LL-Q.T@L@Q))<2e-12
  else:
   residual=0;LL=BB.T@AA+AA@BB
  rr=AA[z:,z:];pr=pf(rr)
  assert abs(pr)>1e-100
  # Normalize only by the NONZERO complementary Pfaffian (not vacuum Pf in singular sector).
  rr_inv=np.linalg.inv(rr);n=len(AA)
  from functools import lru_cache
  @lru_cache(None)
  def Wval(w):
   if len(set(w))!=len(w):return 0j
   invsign=(-1)**sum(i>j for k,i in enumerate(w) for j in w[k+1:])
   W=tuple(sorted(w));wo=[j-z for j in W if j>=z]
   if any(i not in W for i in range(z)):return 0j
   # standard normalized positive-exponent Wick; for ordered even W in nonzero sector
   if len(wo)%2:return 0j
   return invsign*(pf(-rr_inv[np.ix_(wo,wo)]) if wo else 1)
  def fieldvariation(w):
   return sum(BB[j,k]*Wval(w[:i]+(k,)+w[i+1:]) for i,j in enumerate(w) for k in range(n) if abs(BB[j,k])>1e-14)
  def actionvariation(w):
   return sum(LL[i,j]*Wval(w+(i,j)) for i,j in combinations(range(n),2) if abs(LL[i,j])>1e-14)
  tests=[tuple(range(z)),tuple(range(z))+(z,z+1)]
  if z:tests.extend([tuple(range(z-1))+(z+j,) for j in range(3)])
  else:tests+=[(0,1),(2,3),(0,1,2,3)]
  errs=[]
  for w in tests:
   a,b=fieldvariation(w),actionvariation(w);r=np.trace(BB)*Wval(w)
   errs.append(abs(a+b-r)/max(1,abs(a),abs(b),abs(r)))
  assert max(errs)<1e-9
  # q_x can directly be read from sign H: S=Gamma(2D-I).
  signH=G@(2*D-I);q2=-0.5*np.trace(signH.reshape(len(sites),12,len(sites),12),axis1=1,axis2=3).diagonal()
  assert np.max(abs(q-q2))<2e-12
  # Local theta source derivative through weight. Tr index is numerical zero here; local values meaningful.
  print('actual',name,'Hgap',hgap,'GW',gw,'index',nu,'Dnull',z,'max|q_x|',max(abs(q)),'maxPlaquetteChord',chord,'localWardResidual',max(errs),'zeroBlockResidual',residual,'tests',len(tests))

if __name__=='__main__':
 if '--density-only' not in sys.argv:exact()
 actual()
