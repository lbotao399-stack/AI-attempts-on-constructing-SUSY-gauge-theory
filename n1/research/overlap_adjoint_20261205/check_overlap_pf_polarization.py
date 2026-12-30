import numpy as np,itertools,sys
p=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));I=np.eye(4);G=np.array([np.block([[z,-1j*s],[1j*s,z]])for s in p]+[np.block([[z,e2],[e2,z]])]);ch=np.diag([1,1,-1,-1])
def tr(x):return np.trace(x,axis1=-2,axis2=-1)
def calc(N,kint,a,verbose=False):
 p=(np.array(list(itertools.product(range(N),repeat=4)))+.5)*2*np.pi/N
 k=np.array(kint)*2*np.pi/N; a=np.asarray(a)
 m=3-np.cos(p).sum(1); A=m[:,None,None]*I+1j*np.einsum('pa,aij->pij',np.sin(p),G)
 H=ch@A; w=np.sqrt(m*m+np.sum(np.sin(p)**2,1)); S=H/w[:,None,None]
 P=[(I+s*S)/2 for s in [1,-1]]
 D=(I+ch@S)/2; Di=np.linalg.inv(D)
 C=ch@((np.cos(p)@(a*a))[:,None,None]*I-1j*np.einsum('pa,a,aij->pij',np.sin(p),a*a,G))/4
 S1sq=np.zeros_like(H); comm=np.zeros_like(H); bubble=0j
 for s in [-1,1]:
  q=(np.array(list(itertools.product(range(N),repeat=4)))+s*np.array(kint))%N
  q=np.ravel_multi_index(q.T,(N,)*4)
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

def chunk(N,kint,a,step=65536):
 k=np.array(kint)*2*np.pi/N;a=np.asarray(a);t=np.zeros(4,complex)
 def free(p):
  m=3-np.cos(p).sum(1);A=m[:,None,None]*I+1j*np.einsum('pa,aij->pij',np.sin(p),G);H=ch@A;w=np.sqrt(m*m+np.sum(np.sin(p)**2,1));S=H/w[:,None,None];P=[(I+s*S)/2 for s in [1,-1]];Di=np.linalg.inv((I+ch@S)/2)
  return w,P,Di
 for l in range(0,N**4,step):
  p=(np.array(np.unravel_index(np.arange(l,min(l+step,N**4)),(N,)*4)).T+.5)*2*np.pi/N
  w,P,Di=free(p)
  C=ch@((np.cos(p)@(a*a))[:,None,None]*I-1j*np.einsum('pa,a,aij->pij',np.sin(p),a*a,G))/4
  S1sq=np.zeros_like(C);comm=np.zeros_like(C);bubble=0j
  for s in [-1,1]:
   wq,Pq,Dq=free(p+s*k);mid=p+s*k/2
   B=ch@((np.sin(mid)@a)[:,None,None]*I+1j*np.einsum('pa,a,aij->pij',np.cos(mid),a,G))/2
   Bdag=B.conj().swapaxes(-1,-2)
   Z=(P[0]@B@Pq[1]+P[1]@B@Pq[0])*2/(w+wq)[:,None,None];Zd=Z.conj().swapaxes(-1,-2)
   S1sq+=Z@Zd;comm+=B@Zd-Z@Bdag;bubble+=tr(Di@ch@Z@Dq@ch@Zd).sum()/4
  sea=(P[0]@C@P[1]+P[1]@C@P[0])/w[:,None,None];diag=-(P[0]@S1sq@P[0]-P[1]@S1sq@P[1])/2;off=-(P[0]@comm@P[1]-P[1]@comm@P[0])/(2*w[:,None,None])
  t+=np.array([tr(Di@ch@X).sum()/2 for X in [sea,diag,off]]+[-bubble/2])
 return t

for N in [4,6,8]:
 for k,a in [((0,0,0,1),(1,0,0,0)),((0,0,0,1),(0,0,0,1)),((1,1,0,0),(1,-1,0,0)),((1,1,0,0),(1,1,0,0))]:
  t=calc(N,k,a);u=chunk(N,k,a,127)
  assert np.max(np.abs(t-u))<1e-8
  kh=2*np.sin(np.pi*np.array(k)/N)
  sw=N**4*(np.dot(kh,kh)*np.dot(a,a)-np.dot(kh,a)**2)/16
  if abs(sw)<1e-9:
   assert abs(sum(t))<1e-8
   assert abs(sum(t[1:]))>1e-3
  else:
   assert abs(sum(t).imag)<1e-8
  print(N,k,a,sum(t),'Wilson ratio',-sum(t).real/sw if sw>1e-9 else 'longitudinal zero')
print("PASS finite bare Hessian, chunk replay and seagull necessity")

