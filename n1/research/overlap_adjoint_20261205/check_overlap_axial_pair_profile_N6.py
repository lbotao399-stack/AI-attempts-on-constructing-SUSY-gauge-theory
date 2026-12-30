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
 def kernel(M,K,x,y):return np.mean(np.exp(1j*((sp+K)@x-sp@y))[:,None,None]*M,axis=0)
 R0=invD(sp);S0=R0-I;z=np.zeros(4)
 Sxy=kernel(S0,z,xp,yp);Syx=kernel(S0,z,yp,xp);tr=lambda a,b:np.trace(plus@a@minus@b)
 W0=-1.5*tr(Sxy,Syx);print('START',N,P0,'W0',W0,flush=True)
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
  Kxy=[kernel(x,K,xp,yp)for x in sdK];Kyx=[kernel(x,K,yp,xp)for x in sdK]
  Lxy=[kernel(x,L,xp,yp)for x in sdL];Lyx=[kernel(x,L,yp,xp)for x in sdL]
  v=np.zeros(2,complex)
  for mu,nu in it.product(range(4),repeat=2):
   q=Q[mu,nu]
   if abs(q)<1e-15:continue
   H=RO@(Ad[mu]@RJ@B[nu]+Bd[nu]@RI@A[mu]-D2(sp,K,L,mu,nu))@R0
   Hxy=kernel(H,K+L,xp,yp);Hyx=kernel(H,K+L,yp,xp)
   weight=3*q/den/(2*V)
   v[0]+=weight*(tr(Hxy,Syx)+tr(Sxy,Hyx))
   v[1]+=weight*(tr(Kxy[mu],Lyx[nu])+tr(Lxy[nu],Kyx[mu]))
  return v,er
 freeaxes=[i for i in range(3) if P0[i]==0]
 groups={}
 for idx in it.product(range(N),repeat=4):
  key=list(idx);vals=sorted(min(idx[i],N-idx[i]) for i in freeaxes)
  for i,v in zip(freeaxes,vals):key[i]=v
  groups.setdefault(tuple(key),[]).append(idx)
 out=np.zeros(2,complex);err=0.;symerr=0.
 for j,(key,orb) in enumerate(groups.items()):
  v,er=point(key);out+=len(orb)*v;err=max(err,er)
  if j%13==0:
   v2,ee=point(orb[-1]);symerr=max(symerr,np.max(abs(v-v2)))
   assert np.max(abs(v-v2))<1e-14,(key,orb[-1],v,v2)
  if j%20==0:print('progress',N,P0,j,len(groups),'sum',out,'symerr',symerr,flush=True)
 print('RESULT',N,P0,'same/distinct',out,'total',sum(out),'ratio',sum(out)/W0,'groups',len(groups),'ward max',err,'sym max',symerr,flush=True)
run(4,(1,0,0,1))
run(6,(0,0,0,1))
