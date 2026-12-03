import sys,json,math,time
import numpy as np
from scipy.special import ive
from numpy.polynomial.legendre import leggauss
data=json.load(sys.stdin)
sc=2**512
mid=lambda v:(int(v[0])+int(v[1]))/(2*sc)
table=[[mid(row['central']),mid(row['centralWeight']),mid(row['b']),[mid(y) for y in row['nodes']],[mid(y) for y in row['weights']]] for row in data]
N=48; beta=4*np.log(N)
eye=np.eye
s1=np.array([[0,1],[1,0]]);s2=np.array([[0,-1j],[1j,0]]);s3=np.diag([1,-1])
g0=np.diag([1,1,-1,-1]); gs=[np.block([[np.zeros((2,2)),-1j*u],[1j*u,np.zeros((2,2))]]) for u in [s1,s2,s3]]
gam=[eye(4),g0]+gs
p=np.array(np.meshgrid(*[np.arange(N)*2*np.pi/N]*3,indexing='ij')).reshape(3,-1)
sn=np.sin(p)
a=3.5-np.cos(p).sum(0); S=np.sum(sn**2,axis=0); delta=np.sqrt(((a-1)**2+S)*((a+1)**2+S)); rho=2*a/(a*a+1+S+delta)
nrm=delta*(1+rho**N)
def gt(t):
 t=abs(t);return (rho**t-rho**(N-t))/nrm
memo={}
def block(dx):
 if dx not in memo:
  t,*z=dx; z=np.array(z); pd=(p*z[:,None]).sum(0);ct,st=np.cos(pd),np.sin(pd)
  hh=gt(t);be=(gt(t-1)-gt(t+1))/2
  coeff=[np.mean((a*hh-(gt(t-1)+gt(t+1))/2)*ct),np.mean(be*ct)]
  coeff+=list(np.mean(sn*st*hh,axis=1));memo[dx]=np.kron(np.einsum('i,ijk->jk',coeff,gam),eye(3))
 return memo[dx]
def G(A,B):
 return np.block([[block(tuple(x-y for x,y in zip(i,j))) for j in B] for i in A])
A=[(t,x,0,0) for t in [0,1,2] for x in [0,1]]
B=[(17,x,0,0) for x in [0,1]]
S0=[(1,0,0,0)];R0=[(17,0,1,0)]
eig,E=np.linalg.eigh(gs[0]); minus=np.kron(E[:,:2],eye(3)); plus=np.kron(E[:,2:],eye(3))
def proj(n,opp=False):
 return np.block([[ ( (plus if (i%2==0)^opp else minus) if i==j else np.zeros((12,6)) ) for j in range(n)] for i in range(n)])
UA,VA=proj(6,True),proj(6);UB,VB=proj(2,True),proj(2)
AA=VA.conj().T@G(A,A)@UA;BB=VB.conj().T@G(B,B)@UB
AB=VA.conj().T@G(A,B)@UB; BA=VB.conj().T@G(B,A)@UA
As=VA.conj().T@G(A,S0);Bs=VB.conj().T@G(B,S0)
rA=G(R0,A)@UA;rB=G(R0,B)@UB;rs=G(R0,S0)
print("d",BB[0,6],"cross",np.linalg.norm(AB,2),flush=True)
def J(u):
 x,y,z=np.moveaxis(u,-1,0); o=np.zeros_like(x)
 return np.stack([o,-z,y,z,o,-x,-y,x,o],axis=-1).reshape(u.shape[:-1]+(3,3))
def R(q):
 u=q[...,1:]; j=J(u);return eye(3)+2*j@j+2*q[...,0,None,None]*j
def C(q):
 rot=R(q);D=eye(3)-rot
 n=q.shape[1];sz=n*12;v=np.zeros((len(q),sz,sz))
 for k in range(n):
  for p in range(2):
   o=k*12+p*3; v[:,o:o+3,o+6:o+9]=D[:,k];v[:,o+6:o+9,o:o+3]=np.swapaxes(D[:,k],-1,-2)
 return v
def dress(q,GG):
 cc=C(q);M=eye(GG.shape[0])+cc@GG
 return np.linalg.solve(M,cc),np.sqrt(np.linalg.det(M)).real
directions=np.concatenate([eye(3),-eye(3),np.array(np.meshgrid(*[[-1,1]]*3)).reshape(3,-1).T/np.sqrt(3)])
wv=np.array([1/15]*6+[3/40]*8)
d=BB[0,6].real;b=6*beta
rad=np.array([.2,.4]);t=np.sqrt(1-rad**2);L=1+4*d*(1+d)*rad**2
m4=15*ive(4,b)/(b*b*ive(1,b)); m2=3*ive(3,b)/(b*ive(1,b))+4*d*(1+d)*m4
rw=np.linalg.solve(np.stack([t*rad**2*L,t*rad**4]),[m2,m4])
qR=np.concatenate([np.column_stack([np.repeat(ti,14),rr*directions]) for ti,rr in zip(t,rad)])
Z,pB=dress(qR[:,None,:],BB)
W=(rw[:,None]*wv[None,:]).reshape(-1)*pB
print("RW",rw,flush=True)
first=np.einsum('ni,n,nab->iab',qR[:,1:],W,Z,optimize=True)
second=np.array([-np.einsum('n,nab,ncd->adbc',W*qR[:,k+1],Z,Z,optimize=True)+.5*np.einsum('n,nad,ncb->adbc',W*qR[:,k+1],Z,Z,optimize=True) for k in range(3)]).reshape(3,144,144)
tr=np.array([[np.kron(gs[1],eye(3)[:,c,None]@eye(3)[None,k,:]) for c in range(3)] for k in range(3)])
def multiply(x,y):
 return np.concatenate([x[...,0:1]*y[...,0:1]-np.sum(x[...,1:]*y[...,1:],axis=-1,keepdims=True),x[...,0:1]*y[...,1:]+y[...,0:1]*x[...,1:]+np.cross(x[...,1:],y[...,1:])],axis=-1)
def score(q):
 X,pf=dress(q,AA);s0=X@As;S1=X@AB
 u=Bs-BA@s0;Y=BA@S1;d1=rA@S1;z0=rs-rA@s0
 qc=q[:,1].copy();qc[:,1:]*=-1
 a=(multiply(q[:,2],qc)-multiply(q[:,0],qc))[:,1:]
 acc=np.zeros(len(q),complex)
 for k in range(3):
  Z1=first[k]; tau=np.einsum('ij,nji->n',Z1,Y)
  L1=d1@Z1@u-.5*tau[:,None,None]*z0
  L2=rB@(Y.reshape(-1,144)@second[k].T).reshape(-1,12,12)@u
  acc+=np.einsum('nc,cij,nji->n',a,tr[k],L1+L2,optimize=True)
 return pf*acc/4
rad0=np.array([.18,.12,.25]); ax=np.array([[1,0,0],[0,0,1],[0,1,0]])
q0=np.column_stack([np.sqrt(1-rad0**2),rad0[:,None]*ax]);print("fixture",score(q0[None]),flush=True)
xa,wa=leggauss(5);wa/=2
azimuth=np.arange(10)*2*np.pi/10
def grids(s,hs,ws,naz):
 b0=np.sqrt(26+10*s);v=np.array([5+s,0,0,np.sqrt(1-s*s)])/b0;d0=np.array([-v[3],0,0,v[0]])
 flags=azimuth[:naz];n=np.stack([np.zeros(naz),np.cos(flags),np.sin(flags),np.zeros(naz)],axis=-1)
 w=xa[:,None,None]*d0+np.sqrt(1-xa**2)[:,None,None]*n[None,:,:]
 h=np.array(hs); q=h[:,None,None,None]*v+np.sqrt(1-h*h)[:,None,None,None]*w
 weights=np.broadcast_to(np.array(ws)[:,None,None]*wa[None,:,None]/naz,q.shape[:-1])
 return q.reshape(-1,4),weights.reshape(-1)
glob=[]
for s,sw,bs,hs,ws in table:
 phi=np.log(2*ive(1,bs)/bs)+bs
 glob.append(np.log(sw)+4*beta*s+2*phi)
glob=np.exp(np.array(glob)-max(glob));glob/=glob.sum()
print("outer diagnostics",np.sum(glob[70:]),np.sum(glob[80:]),flush=True)
acc=0j
for j,(s,sw,bs,hs,ws) in enumerate(table[:90]):
 qL,wL=grids(s,hs,ws,1);qR,wR=grids(s,hs,ws,10)
 qC=np.array([s,0,0,np.sqrt(1-s*s)])
 q=np.stack([np.repeat(qL,len(qR),axis=0),np.broadcast_to(qC,(len(qL)*len(qR),4)),np.tile(qR,(len(qL),1))],axis=1)
 val=np.concatenate([score(q[k:k+250]) for k in range(0,len(q),250)])
 raw=np.dot(val,np.repeat(wL,len(qR))*np.tile(wR,len(qL)));acc+=glob[j]*raw
 if (j+1)%10==0 or j==0: print("central",j+1,raw,acc,"tailMass",sum(glob[j+1:]),flush=True)
print("FINAL_FLOAT",acc,flush=True)
