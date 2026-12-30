import numpy as np,itertools,sys
p=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));I=np.eye(4);G=np.array([np.block([[z,-1j*s],[1j*s,z]])for s in p]+[np.block([[z,e2],[e2,z]])]);ch=np.diag([1,1,-1,-1])
def tr(x):return np.trace(x,axis1=-2,axis2=-1)
def calc(shape,kint,a,verbose=False):
 N=np.array(shape)
 p=(np.array(list(itertools.product(*(range(n)for n in N))))+.5)*2*np.pi/N
 k=np.array(kint)*2*np.pi/N; a=np.asarray(a)
 m=3-np.cos(p).sum(1); A=m[:,None,None]*I+1j*np.einsum('pa,aij->pij',np.sin(p),G)
 H=ch@A; w=np.sqrt(m*m+np.sum(np.sin(p)**2,1)); S=H/w[:,None,None]
 P=[(I+s*S)/2 for s in [1,-1]]
 D=(I+ch@S)/2; Di=np.linalg.inv(D)
 C=ch@((np.cos(p)@(a*a))[:,None,None]*I-1j*np.einsum('pa,a,aij->pij',np.sin(p),a*a,G))/4
 S1sq=np.zeros_like(H); comm=np.zeros_like(H); bubble=0j
 for s in [-1,1]:
  q=(np.array(list(itertools.product(*(range(n)for n in N))))+s*np.array(kint))%N
  q=np.ravel_multi_index(q.T,tuple(N))
  mid=p+s*k/2
  B=ch@((np.sin(mid)@a)[:,None,None]*I+1j*np.einsum('pa,a,aij->pij',np.cos(mid),a,G))/2
  # B maps p+s*k to p, midpoint sign unchanged
  Bdag=B.conj().swapaxes(-1,-2)
  den=(w+w[q])[:,None,None]
  Z=(P[0]@B@P[1][q]+P[1]@B@P[0][q])*2/den
  Zd=Z.conj().swapaxes(-1,-2)
  S1sq+=Z@Zd
  comm+=B@Zd-Z@Bdag
  bubble+=tr(Di@ch@Z@Di[q]@ch@Zd).sum()/4
 sea=(P[0]@C@P[1]+P[1]@C@P[0])/w[:,None,None]
 diag=-(P[0]@S1sq@P[0]-P[1]@S1sq@P[1])/2
 off=-(P[0]@comm@P[1]-P[1]@comm@P[0])/(2*w[:,None,None])
 # log Pf adjoint Majorana = 1/2 sum charges +/-; neutral absent, ± same coefficient.
 terms=np.array([tr(Di@ch@X).sum()/2 for X in [sea,diag,off]]+[-bubble/2])
 return terms

shape=(2,2,2,4); sites=list(itertools.product(*(range(n)for n in shape))); ix={x:i for i,x in enumerate(sites)}; V=len(sites); IC=np.eye(4*V)
def dense(t,kint,a):
 k=2*np.pi*np.array(kint)/shape
 W=3*IC.astype(complex)
 for x in sites:
  for mu in range(4):
   y=list(x);y[mu]=(y[mu]+1)%shape[mu];y=tuple(y);i=4*ix[x];j=4*ix[y];sg=-1 if x[mu]==shape[mu]-1 else 1
   phase=t*a[mu]*np.cos(k@x+k[mu]/2);u=np.exp(1j*phase)
   W[i:i+4,j:j+4]+=sg*(G[mu]-I)*u/2
   W[j:j+4,i:i+4]+=sg*(-G[mu]-I)*u.conjugate()/2
 chb=np.kron(np.eye(V),ch);ev,U=np.linalg.eigh(chb@W);D=(IC+chb@(U*np.sign(ev))@U.conj().T)/2
 return np.linalg.slogdet(D)[1]
m=dense(0,(0,0,0,1),(1,0,0,0))
for a in [(1,0,0,0),(0,0,0,1),(1,0,0,1)]:
 k=(0,0,0,1);tm=calc(shape,k,a)
 print("dense validation",a,tm,sum(tm))
 for t in [.01,.003,.001]:
  print(t,(dense(t,k,a)+dense(-t,k,a)-2*m)/(2*t*t))

