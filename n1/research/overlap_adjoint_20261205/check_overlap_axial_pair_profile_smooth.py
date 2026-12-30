
import runpy,numpy as np,itertools as it
from pathlib import Path
from math import pi
m=runpy.run_path(str(Path(__file__).with_name('check_overlap_q_hessian.py')))
G=m['G'];Ga=m['Gamma'];I=m['I'];spec=m['spec'];vert=m['vert'];ordered=m['ordered'];plus=(I+Ga)/2;minus=(I-Ga)/2
def invD(p):
 w=3-np.sum(np.cos(p),axis=1);W=w[:,None,None]*I+1j*np.einsum('na,aij->nij',np.sin(p),G)
 return np.linalg.inv((I+W/np.sqrt(w*w+np.sum(np.sin(p)**2,axis=1))[:,None,None])/2)
def D1(p,k,mu):
 eo,Eo=spec(p+k);ei,Ei=spec(p);a=vert(p,k,mu)
 X=sum(Eo[s]@a@Ei[1-s] for s in range(2))*2/(eo+ei)[:,None,None]
 return Ga@X/2
def D2ord(p,k,l,mu,nu):
 E=[spec(p+k+l),spec(p+l),spec(p)];a,b=vert(p+l,k,mu),vert(p,l,nu)
 Y=np.zeros((len(p),4,4),complex)
 for r,s,t in it.product(range(2),repeat=3):
  inds=(r,s,t)
  if r==s==t:continue
  minor=1 if sum(inds)==1 else 0;j=inds.index(minor);u,v=[n for n in range(3) if n!=j]
  x=[(2*inds[n]-1)*E[n][0] for n in range(3)]
  d=2*(2*minor-1)/((x[j]-x[u])*(x[j]-x[v]))
  Y+=d[:,None,None]*(E[0][1][r]@a@E[1][1][s]@b@E[2][1][t])
 return Ga@Y/2
def D2(p,k,l,mu,nu):
 Y=D2ord(p,k,l,mu,nu)+D2ord(p,l,k,nu,mu)
 if mu==nu:
  eo,Eo=spec(p+k+l);ei,Ei=spec(p);t=p[:,mu]+(k[mu]+l[mu])/2
  a=Ga@(1j*np.sin(t)[:,None,None]*G[mu]-np.cos(t)[:,None,None]*I)
  Y+=Ga@sum(Eo[s]@a@Ei[1-s] for s in range(2))/(eo+ei)[:,None,None]
 return Y
def run(N,P0):
 V=N**4;sp=np.array(list(it.product(*[2*pi*(np.arange(N)+.5)/N]*4)))
 P=2*pi*np.array(P0)/N;xp=np.zeros(4);yp=np.array([0,0,0,N//2])
 axes=(0,1,2,3);neg=(-np.arange(N))%N;shape=(N,)*4
 r=np.minimum(np.arange(N)/N,1-np.arange(N)/N);u=1-(r/.18)**2
 bump=np.zeros(N);bump[u>0]=np.exp(-.1/u[u>0])
 f=np.einsum('a,b,c,d->abcd',bump,bump,bump,bump);g=np.roll(f,N//2,axis=3)
 c=np.cos(2*pi*np.arange(N)/N);eta=lambda x:np.exp(-1/np.maximum(x,1e-300))*(x>0)
 F=eta(c+.3)/(eta(c+.3)+eta(.3-c));F4=np.broadcast_to(F,shape)
 assert np.all(F4[f>0]==1) and np.all(F4[g>0]==0)
 print('plateau samples',F,'Fhat',np.fft.fft(F)/N,'support',np.count_nonzero(f),flush=True)
 fh=np.fft.fftn(f)/V;gh=np.fft.fftn(g)/V
 def reverse(x):
  for a in axes:x=np.take(x,neg,axis=a)
  return x
 rgh=reverse(gh)
 def smear(M,K,Q,L):
  M=M.reshape(*shape,4,4);Q=Q.reshape(*shape,4,4)
  A=np.fft.fftn(M[...,0:2,2:4],axes=axes);B=np.fft.fftn(Q[...,2:4,0:2],axes=axes)
  T=np.fft.ifftn(np.einsum('...ab,...ba->...',reverse(A),B),axes=axes)
  ki=np.rint(K*N/(2*np.pi)).astype(int);li=np.rint(L*N/(2*np.pi)).astype(int)
  return np.sum(T*np.roll(fh,tuple(ki),axes)*np.roll(rgh,tuple(-li),axes))
 R0=invD(sp);S0=R0-I;z=np.zeros(4)
 W0=-1.5*smear(S0,z,S0,z);print('START SMOOTH',N,P0,'W0',W0,flush=True)
 def hat2(k):return 4*np.sum(np.sin(k/2)**2)
 def point(idx):
  k=2*pi*np.array(idx)/N;l=P-k;den=hat2(k)*hat2(l)
  if den<1e-13:return np.zeros(2,complex),0.
  Q=np.array([[np.mean(ordered(sp,k,l,mu,nu)+ordered(sp,l,k,nu,mu)) for nu in range(4)]for mu in range(4)])
  er=max(np.max(abs((2*np.sin(k/2))@Q)),np.max(abs(Q@(2*np.sin(l/2)))))
  K,L=-k,-l;RI=invD(sp+K);RJ=invD(sp+L);RO=invD(sp+K+L)
  A=[D1(sp,K,mu) for mu in range(4)];B=[D1(sp,L,nu) for nu in range(4)]
  Ad=[D1(sp+L,K,mu) for mu in range(4)];Bd=[D1(sp+K,L,nu) for nu in range(4)]
  sdK=[-RI@a@R0 for a in A];sdL=[-RJ@b@R0 for b in B]
  v=np.zeros(2,complex)
  for mu,nu in it.product(range(4),repeat=2):
   q=Q[mu,nu]
   if abs(q)<1e-15:continue
   H=RO@(Ad[mu]@RJ@B[nu]+Bd[nu]@RI@A[mu]-D2(sp,K,L,mu,nu))@R0
   weight=3*q/den/(2*V)
   v[0]+=weight*(smear(H,K+L,S0,z)+smear(S0,z,H,K+L))
   v[1]+=weight*(smear(sdK[mu],K,sdL[nu],L)+smear(sdL[nu],L,sdK[mu],K))
  return v,er
 freeaxes=[i for i in range(3) if P0[i]==0]
 groups={}
 for idx in it.product(range(N),repeat=4):
  key=list(idx);vals=sorted(min(idx[i],N-idx[i]) for i in freeaxes)
  for i,v in zip(freeaxes,vals):key[i]=v
  key[3]=min(idx[3],(P0[3]-idx[3])%N)
  groups.setdefault(tuple(key),[]).append(idx)
 out=np.zeros(2,complex);err=0.;symerr=0.
 for j,(key,orb) in enumerate(groups.items()):
  v,er=point(key);out+=len(orb)*v;err=max(err,er)
  if j%13==0:
   v2,ee=point(orb[-1]);symerr=max(symerr,np.max(abs(v-v2)))
   assert np.max(abs(v-v2))<1e-14,(key,orb[-1],v,v2)
  if j%20==0:print('progress',N,P0,j,len(groups),'sum',out,'symerr',symerr,flush=True)
 print('RESULT',N,P0,'same/distinct',out,'total',sum(out),'ratio',sum(out)/W0,'groups',len(groups),'ward max',err,'sym max',symerr,flush=True)
run(6,(0,0,0,1))
run(6,(0,0,0,3))

