# Independent exact bare sign, implicit Eh2, local resolvent and mixed path tests
Signed Dot D01 numerical lane Dec27. Same scope as D01-raw-A2-F1-external-Eh2-internal and D01-raw-A2-F1-internal-Eh2-mixed. Actual bare P1 Wilson sign noncommuting adjoint mixed derivative errors≤1.01e−7 at h=.0003 (central difference O(h²)); direct complete curved M3 implicit moving-H ordered AB/BA exact matrix comparison errors1.54e−15,1.82e−15. Local resolvent internal full P2V independent direct divided-difference selected rows at aliases40,7,63 errors7.15e−14,1.25e−15,1.61e−15; mixed external/internal arbitrary source row exact comparison2.84e−16; mixed S2 paths selected Fourier spot errors≤7.98e−15. Quadrature consistency not interval-certified. To replay selected local tests, replace final execution tail of corresponding complete scripts with tails at bottom.

Bare sign test:
```python
import numpy as np,itertools as it
from math import pi
from scipy.linalg import expm,block_diag
G=np.array([[[0,0,0,-1j],[0,0,-1j,0],[0,1j,0,0],[1j,0,0,0]],[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],[[0,0,-1j,0],[0,0,0,1j],[1j,0,0,0],[0,-1j,0,0]],[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]],complex)
I=np.eye(4,dtype=complex);Gamma=np.diag([1,1,-1,-1]);L=3;j=4
al=np.array(list(it.product(range(-1,2),repeat=4)));R=len(al);N=4*R;plus=np.array([4*l+i for l in range(R)for i in (0,1)]);minus=np.array([4*l+i for l in range(R)for i in (2,3)])
perms=list(it.permutations(range(4)))


def H0(q):
 q=np.asarray(q);sn=np.sin(q);m=3-np.sum(np.cos(q),axis=-1)
 return Gamma@(m[...,None,None]*I+1j*np.einsum('...i,iab->...ab',sn,G))
def eig(q):
 h=H0(q);w=np.sqrt((3-np.sum(np.cos(q),axis=-1))**2+np.sum(np.sin(q)**2,axis=-1));P=(I+h/w[...,None,None])/2
 return w,[I-P,P]
def dh(q,k,mu):
 return Gamma@(np.cos(q[...,mu]+k[...,mu]/2)[...,None,None]*G[mu]-1j*np.sin(q[...,mu]+k[...,mu]/2)[...,None,None]*I)
def d2h(q,k,l,mu,nu):
 if mu!=nu:return np.zeros(q.shape[:-1]+(4,4),complex)
 t=q[...,mu]+(k[...,mu]+l[...,mu])/2
 return -.5*Gamma@(np.cos(t)[...,None,None]*I-1j*np.sin(t)[...,None,None]*G[mu])
def dd2(ws,signs):
 n=sum(signs)
 if n in (0,3):return np.zeros_like(ws[0]+ws[1]+ws[2])
 if n==1:
  i=signs.index(1);j,k=[q for q in range(3)if q!=i];return 1/((ws[i]+ws[j])*(ws[i]+ws[k]))
 i=signs.index(0);j,k=[q for q in range(3)if q!=i];return -1/((ws[i]+ws[j])*(ws[i]+ws[k]))
def P2ord(q,k,l,mu,nu):
 wo,Po=eig(q+k+l);wm,Pm=eig(q+l);wi,Pi=eig(q)
 V=dh(q+l,k,mu);W=dh(q,l,nu)
 out=np.zeros_like(V)
 for a,b,c in it.product((0,1),repeat=3):
  d=dd2([wo,wm,wi],[a,b,c]);out+=d[...,None,None]*(Po[a]@V@Pm[b]@W@Pi[c])
 HH=d2h(q,k,l,mu,nu)
 out+=(Po[1]@HH@Pi[0]+Po[0]@HH@Pi[1])/(wo+wi)[...,None,None]
 return out
# exact mixed finite spectral check actual sparse Wilson path operator, noncommuting adjoint colors
p=np.array([.3,.4,.5,.6]);k=np.array([.13,.17,.09,.21]);l=np.array([.07,-.11,.16,.19])
col=np.zeros((3,3,3))
for perm in it.permutations(range(3)):col[perm]=(-1)**sum(perm[i]>perm[j]for i in range(3)for j in range(i+1,3))
ps=[p,p+k,p+l,p+k+l];d=12;W0=block_diag(*[np.kron(H0(q),np.eye(3))for q in ps])
def put(A,i,j,M):
 A[i*d:(i+1)*d,j*d:(j+1)*d]=M;A[j*d:(j+1)*d,i*d:(i+1)*d]=M.conj().T
for mu,nu in [(0,0),(0,1),(1,0)]:
 A=np.zeros_like(W0);B=np.zeros_like(W0);C=np.zeros_like(W0)
 for i,j in [(0,1),(2,3)]:put(A,j,i,np.kron(dh(ps[i],k,mu),col[0]))
 for i,j in [(0,2),(1,3)]:put(B,j,i,np.kron(dh(ps[i],l,nu),col[1]))
 put(C,3,0,np.kron(d2h(p,k,l,mu,nu),col[0]@col[1]+col[1]@col[0]))
 ref=np.kron(P2ord(p,k,l,mu,nu),col[0]@col[1])+np.kron(P2ord(p,l,k,nu,mu),col[1]@col[0])
 def ev(t,u):
  x,U=np.linalg.eigh(W0+t*A+u*B+t*u*C);return (U*(x>0))@U.conj().T
 for h in (1e-3,3e-4):
  v=(ev(h,h)-ev(-h,h)-ev(h,-h)+ev(-h,-h))/(4*h*h)
  rel=np.linalg.norm(v[36:,:12]-ref)/np.linalg.norm(ref)
  print('literal bare P2 Wilson sign',mu,nu,h,np.linalg.norm(ref),rel,flush=True);assert rel<1e-5

```

Implicit complete moving-H comparison:
```python
import numpy as np,itertools as it
from math import pi
from scipy.linalg import expm,block_diag
G=np.array([[[0,0,0,-1j],[0,0,-1j,0],[0,1j,0,0],[1j,0,0,0]],[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],[[0,0,-1j,0],[0,0,0,1j],[1j,0,0,0],[0,-1j,0,0]],[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]],complex)
I=np.eye(4,dtype=complex);Gamma=np.diag([1,1,-1,-1]);L=3;j=4
al=np.array(list(it.product(range(-1,2),repeat=4)));R=len(al);N=4*R;plus=np.array([4*l+i for l in range(R)for i in (0,1)]);minus=np.array([4*l+i for l in range(R)for i in (2,3)])
perms=list(it.permutations(range(4)))

from functools import lru_cache
J=6;kappa=1.;Cspin=np.array([[0,1],[-1,0]],complex);planes=list(it.combinations(range(4),2));GG=np.array([(G[i]@G[j])[2:,2:]for i,j in planes])
@lru_cache(None)
def aliases(M):return np.array(list(it.product(range(-(M//2),M//2+1),repeat=4)))
def w(x,M=L,pow=j):return (np.sinc(M*x/(2*pi))/np.sinc(x/(2*pi)))**pow
def graph(q,M):
 aa=aliases(M);out=[];step=max(1,500000//len(aa))
 for i in range(0,len(q),step):
  kk=(q[i:i+step,None,:]+2*pi*aa[None,:,:])/M;b=np.prod(w(kk,M),axis=-1);sn=np.sin(kk);k=3-np.sum(np.cos(kk),axis=-1);om=np.sqrt(k*k+np.sum(sn*sn,axis=-1));den=np.where(k<0,np.sum(sn*sn,axis=-1)/(om-k),om+k);out.append(np.sum(b[:,:,None]**2*sn/den[:,:,None],axis=1)/M)
 return np.concatenate(out)
def band(q,M):
 v=graph(q,M);return (I+Gamma@((1-np.sum(v*v,axis=1))[:,None,None]*I+2j*np.einsum('ni,ijk->njk',v,G))/(1+np.sum(v*v,axis=1))[:,None,None])/2
@lru_cache(None)
def flat(pt,M):
 p=np.array(pt);q=(p+2*pi*al)/L;proj=band(q,M);P=block_diag(*proj);H=band(p[None,:],M*L)[0];t=L**(-.5)*np.prod(w(q),axis=1);S=np.concatenate([x*I for x in t],axis=1)
 AF=np.vstack([np.eye(N)[plus],S[2:,:]]);AG=np.vstack([S.conj().T[plus,:],I[2:,:]]);Z=AF@P@AF.conj().T+AG@(I-H)@AG.conj().T;iv=np.linalg.inv(Z);K=P@AF.conj().T@iv;T=(I-H)@AG.conj().T@iv;return q,proj,P,H,S,AF,AG,K,T,K@AF,K@AG@H,T@AF
def pathco(q,k,mu):
 den=np.expm1(1j*k[mu]);f=np.zeros(len(q),complex)
 for perm in perms:
  a=perm.index(mu);bef=perm[:a];aft=perm[a+1:]
  val=(w(q[:,mu]+k[mu])-w(q[:,mu]))/den
  if bef:val*=np.prod(w(q[:,bef]+k[list(bef)]),axis=1)
  if aft:val*=np.prod(w(q[:,aft]),axis=1)
  f+=val
 return f/24*L**(-.5)*np.exp(1j*k[mu]/2)
def covP(q,k,mu,M):
 acc=np.zeros((len(q),4,4),complex);before={}
 for perm in perms:
  bef=tuple(sorted(perm[:perm.index(mu)]));before[bef]=before.get(bef,0)+1
 for bef,count in before.items():
  shift=np.zeros(4);shift[list(bef)]=k[list(bef)]
  z=q+shift;z2=z.copy();z2[:,mu]+=k[mu]
  acc+=count*(band(z2,M)-band(z,M))
 return acc/24*np.exp(1j*k[mu]/2)/np.expm1(1j*k[mu])


# Fourier signed path derivative exact, general symbol F callback.
from collections import Counter
def first(F,p,k,mu):
 z=0
 for perm in perms:
  before=perm[:perm.index(mu)];a=p.copy();a[list(before)]+=k[list(before)];b=a.copy();b[mu]+=k[mu]
  z+= (F(b)-F(a))/(2j*np.sin(k[mu]/2))
 return z/24
def second(F,p,k,l,mu,nu):
 A=B=0
 for perm in perms:
  bk=perm[:perm.index(mu)];bl=perm[:perm.index(nu)]
  a=p.copy();a[list(bk)]+=k[list(bk)];a[list(bl)]+=l[list(bl)]
  if mu!=nu:
   b=a.copy();b[mu]+=k[mu];c=a.copy();c[nu]+=l[nu];d=b.copy();d[nu]+=l[nu]
   v=(F(d)-F(c)-F(b)+F(a))/(2j*np.sin(k[mu]/2))/(2j*np.sin(l[nu]/2))
   if perm.index(mu)<perm.index(nu):A+=v
   else:B+=v
  else:
   def Delta(m):
    b=a.copy();b[mu]+=m
    return (F(b)-F(a))/(2j*np.sin(m/2))
   K=k[mu];L0=l[mu];d=Delta(K+L0)
   A+=(d-np.exp(1j*K/2)*Delta(L0))/np.expm1(1j*K)+d/2
   B+=(d-np.exp(1j*L0/2)*Delta(K))/np.expm1(1j*L0)+d/2
 return A/24,B/24

# read full alias flat blocks, no dense color: separately ordered AB/BA coefficients.
L=3;M=3;p=np.array([.30,.40,.50,.60]);k=np.array([.13,.17,.09,.21]);l=np.array([.07,-.11,.16,.19]);mu=0;nu=1
Pset=[p,p+L*k,p+L*l,p+L*(k+l)]
# per node/momentum edges. keys (output,input,word), word 0 (flat),1 k,2 l,3 kl,4 lk.
edges=[(1,0,1),(3,2,1),(2,0,2),(3,1,2),(3,0,3),(3,0,4)]
meta={1:k,2:l}
def prod(A,B):
 out={}
 for (i,j,w1),a in A.items():
  for (jj,h,w2),b in B.items():
   if j!=jj:continue
   if w1==0:w=w2
   elif w2==0:w=w1
   elif (w1,w2)==(1,2):w=3
   elif (w1,w2)==(2,1):w=4
   else:continue
   v=a@b;key=(i,h,w);out[key]=out.get(key,0)+v
 return out
def add(A,B,s=1):
 out=A.copy()
 for k,v in B.items():out[k]=out.get(k,0)+s*v
 return out
def scale(A,s):return {k:s*v for k,v in A.items()}
def inv(A):
 F={(i,i,0):np.linalg.inv(A[i,i,0])for i in range(4)}
 D={k:v for k,v in A.items()if k[2]}
 FD=prod(F,D)
 return add(add(F,prod(FD,F),-1),prod(prod(FD,FD),F))
def diagJ(mats):return {(i,i,0):m for i,m in enumerate(mats)}
def normBand(J):
 B0={k:v for k,v in J.items()if k[2]==0};I0=diagJ([np.eye(v.shape[0])for v in B0.values()])
 C=add(prod(J,J),I0,-1);C={k:v for k,v in C.items()if k[2]}
 return scale(add(I0,prod(J,add(add(I0,scale(C,-.5)),scale(prod(C,C),.375)))),.5)
@lru_cache(None)
def bandV(t,m):
 q=np.array(t).reshape(-1,4);return 2*band(q,m)-I
# second/first support vectorized; same symbols as prior formula except x is batch.
def firstV(F,p,k,mu):
 z=0
 for perm in perms:
  a=p.copy();before=list(perm[:perm.index(mu)]);a[...,before]+=k[before];b=a.copy();b[...,mu]+=k[mu]
  z+=(F(b)-F(a))/(2j*np.sin(k[mu]/2))
 return z/24
def secondV(F,p,k,l,mu,nu):
 A=B=0
 for perm in perms:
  bk=list(perm[:perm.index(mu)]);bl=list(perm[:perm.index(nu)])
  a=p.copy();a[...,bk]+=k[bk];a[...,bl]+=l[bl]
  if mu!=nu:
   b=a.copy();b[...,mu]+=k[mu];c=a.copy();c[...,nu]+=l[nu];dd=b.copy();dd[...,nu]+=l[nu]
   v=(F(dd)-F(c)-F(b)+F(a))/(2j*np.sin(k[mu]/2))/(2j*np.sin(l[nu]/2))
   if perm.index(mu)<perm.index(nu):A+=v
   else:B+=v
  else:
   def Delta(m):
    b=a.copy();b[...,mu]+=m
    return (F(b)-F(a))/(2j*np.sin(m/2))
   K=k[mu];L0=l[mu];d=Delta(K+L0)
   A+=(d-np.exp(1j*K/2)*Delta(L0))/np.expm1(1j*K)+d/2
   B+=(d-np.exp(1j*L0/2)*Delta(K))/np.expm1(1j*L0)+d/2
 return A/24,B/24
def covJet(F,qs,k,l,mk,ml,unpack):
 B=diagJ([unpack(F(q))for q in qs]);Bd=diagJ([v.conj().T for v in B.values()])
 for i,j,w in edges:
  if w in (1,2):
   m=mk if w==1 else ml;h=k if w==1 else l
   B[i,j,w]=unpack(firstV(F,qs[j],h,m));Bd[i,j,w]=-unpack(firstV(F,qs[i],-h,m)).conj().T
  elif w==3:
   A,C=secondV(F,qs[j],k,l,mk,ml);Ar,Cr=secondV(F,qs[i],-k,-l,mk,ml)
   B[i,j,3]=unpack(A);B[i,j,4]=unpack(C);Bd[i,j,3]=unpack(Cr).conj().T;Bd[i,j,4]=unpack(Ar).conj().T
 return B,Bd
qs=[(P+2*pi*al)/L for P in Pset];qco=[P[None,:]for P in Pset]
BP,BPd=covJet(lambda q:bandV(tuple(q.ravel()),M),qs,k,l,mu,nu,lambda q:block_diag(*q))
BH,BHd=covJet(lambda q:bandV(tuple(q.ravel()),M*L),qco,L*k,L*l,mu,nu,lambda q:q[0])
print('Hermitian B raw coef errors',max(np.linalg.norm(BP[z]-BPd[z])for z in BP),max(np.linalg.norm(BH[z]-BHd[z])for z in BH),flush=True)
P=normBand(BP);H=normBand(BH)
S,Sd=covJet(lambda q:L**(-.5)*np.prod(w(q),axis=-1),qs,k,l,mu,nu,lambda v:np.concatenate([x*I for x in v],axis=1))
AF={};AG={};AFd={};AGd={}
for z in S:
 flat=z[2]==0
 AF[z]=np.vstack([np.eye(N)[plus] if flat else np.zeros((len(plus),N)),S[z][2:,:]])
 AG[z]=np.vstack([Sd[z][plus,:],I[2:,:] if flat else np.zeros((2,4))])
 AFd[z]=np.hstack([np.eye(N)[:,plus] if flat else np.zeros((N,len(plus))),Sd[z][:,2:]])
 AGd[z]=np.hstack([S[z][:,plus],I[:,2:] if flat else np.zeros((4,2))])
II=add(diagJ([I]*4),H,-1)
Z=add(prod(prod(AF,P),AFd),prod(prod(AG,II),AGd))
V=inv(Z);K=prod(prod(P,AFd),V);T=prod(prod(II,AGd),V)
MM=prod(K,AF);Eh=prod(prod(K,AG),H);Y=prod(prod(T,AG),H)
for label,B in [('Z',Z),('M',MM),('Eh',Eh),('Y',Y)]:
 print(label,'first',np.linalg.norm(B[1,0,1]),'mixed AB BA',np.linalg.norm(B[3,0,3]),np.linalg.norm(B[3,0,4]),flush=True)
# identities including occupied P-projection and flat rectangular source.
def ck(A,B):return max(np.linalg.norm(A[z]-B.get(z,0))for z in A)
print('jet proj P H',ck(prod(P,P),P),ck(prod(H,H),H),'inverse',ck(prod(Z,V),diagJ([np.eye(len(Z[i,i,0]))for i in range(4)])),flush=True)

# direct implicit ordered mixed Eh formula with moving H.
for word,m1,m2,mid in [(3,1,2,2),(4,2,1,1)]:
 z=(3,0,word);a=(3,mid,m1);b=(mid,0,m2)
 Vv=P[z]@Eh[0,0,0]+P[a]@Eh[b]
 Rr=AG[z]@H[0,0,0]-AF[z]@Eh[0,0,0]+AG[a]@(-Y[b])-AF[a]@Eh[b]+AG[a]@H[b]+AG[3,3,0]@H[z]
 ans=(np.eye(N)-MM[3,3,0])@Vv+K[3,3,0]@Rr-Eh[3,3,0]@H[a]@(-Y[b])
 print('implicit mixed Eh',word,np.linalg.norm(ans-Eh[z]),flush=True)
 assert np.linalg.norm(ans-Eh[z])<1e-11

```

Internal local resolvent exact-row test replacement tail (the fast complete script defines P2V_res, etc.; replace from 'P=np.array([.51' after all function definitions):
```python
P=np.array([.51,.39,.33,.21]);p=np.array([.02,.03,.04,.03]);q,A0,At,Cm,Qm,_=G['rootMean'](P,1);Eh=S['flat'](tuple(-p),1)[-2]
res=P2V_res(-p,P,Cm,Eh,48).reshape(R,4,4)
q0=(-p+2*np.pi*al)/L;k=(P+2*np.pi*al)/L;l=(-P+2*np.pi*al)/L;neg=np.array([4*rid(-x)+mu for x in al for mu in range(4)]);Cross=Cm[:,neg];E0=Eh.reshape(R,4,4)
for r in [40,7,63]:
 nidx=np.array([[rid(al[r]-a-m)for m in al]for a in al]);direct=0
 for mu,nu in it.product(range(4),repeat=2):
  tmp=P2ord(q0[:,None,:],k[None,:,:],l[nidx],mu,nu)
  W=Cross[mu::4,nu::4][np.arange(R)[None,:],nidx]
  direct=direct+np.einsum('imab,ibc,im->ac',tmp,E0,W,optimize=True)
 print('direct vs local contracted P2 row',r,np.linalg.norm(direct),np.linalg.norm(res[r]),np.linalg.norm(direct-res[r]),flush=True)
 assert np.linalg.norm(direct-res[r])<1e-9*max(1,np.linalg.norm(direct))

```

Mixed local resolvent/S2 path replacement tail (mixed complete script similarly):
```python
P=np.array([.51,.39,.33,.21]);p=np.array([.02,.03,.04,.03]);pin=-p;pout=-P
q0=(pin+2*np.pi*al)/L;kg=(-P+2*np.pi*al)/L;ke=(p+2*np.pi*al)/L
Eh=S['flat'](tuple(pin),1)[-2];rng=np.random.default_rng(11)
j=4*13+2;m=13;nu=2;n=43;mu=1
Atr=np.zeros((R,4));Atr[n,mu]=.7;W=np.zeros((N,2,N),complex);W[j]=rng.normal(size=(2,N))+1j*rng.normal(size=(2,N))
pp=P2ord(q0,ke[n],kg[m],mu,nu)*.7
perm=np.array([rid(l+al[n]+al[m])for l in al])
v=np.zeros((R,4,4),complex);v[perm]=pp@Eh.reshape(R,4,4)
ref=W[j]@v.reshape(N,4);ans=localMixedP2read(pin,P,p,Atr,W,Eh,32)
print('local mixed P2 direct selected',np.linalg.norm(ref),np.linalg.norm(ans),np.linalg.norm(ref-ans),flush=True);assert np.linalg.norm(ref-ans)<1e-10
# exact second spin path scalar reference direct ordered geometric sum for a chosen input alias.
Sf=S2mix_path(pin,P,p,Atr,False)
def Wsym(q):return L**(-.5)*np.prod(S['w'](q))
def S2direct(q,k,l,mu,nu):
 r=0j
 for o in it.permutations(range(4)):
  bk=o[:o.index(mu)];bl=o[:o.index(nu)];a=q.copy();a[list(bk)]+=k[list(bk)];a[list(bl)]+=l[list(bl)]
  if mu!=nu:
   if o.index(mu)>o.index(nu):continue
   b=a.copy();b[mu]+=k[mu];cc=a.copy();cc[nu]+=l[nu];d=b.copy();d[nu]+=l[nu]
   r+=(Wsym(d)-Wsym(b)-Wsym(cc)+Wsym(a))/(2j*np.sin(k[mu]/2))/(2j*np.sin(l[nu]/2))
  else:
   def D(h):
    x=a.copy();x[mu]+=h
    return (Wsym(x)-Wsym(a))/(2j*np.sin(h/2))
   d=D(k[mu]+l[mu]);r+=(d-np.exp(1j*k[mu]/2)*D(l[mu]))/np.expm1(1j*k[mu])+d/2
 return r/24
for i in [0,40,63]:
 ref=.7*S2direct(q0[i],ke[n],kg[m],mu,nu);print('mixed S2 path direct selected',i,Sf[j,i],ref,abs(Sf[j,i]-ref),flush=True);assert abs(Sf[j,i]-ref)<1e-11

```

Author-lane finite selected-loop primitive, archived for independent replay. No integrated anomalous/source coefficient or score claim.
