"""Literal overlap projector derivative, pair-current transgression, shortest-link divergence.
Finite floating diagnostic only; exact identities stated in companion note.
"""
import itertools as it, numpy as np
shape=(2,2,4,4);sites=list(it.product(*(range(i) for i in shape)));idx={x:i for i,x in enumerate(sites)}
S=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]]);I2=np.eye(2,dtype=complex)
g=np.array([[[0,0,0,-1j],[0,0,-1j,0],[0,1j,0,0],[1j,0,0,0]],[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],[[0,0,-1j,0],[0,0,0,1j],[1j,0,0,0],[0,-1j,0,0]],[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]],complex)
chi=np.array([1,1,-1,-1]);V=len(sites);N=12*V;G=np.tile(np.repeat(chi,3),V)
keys=[(x,m) for x in sites for m in range(4)]
def nb(x,m,sg=1):y=list(x);y[m]=(y[m]+sg)%shape[m];return tuple(y)
def dag(x):return x.conj().T
def adj(u):return np.einsum('aij,bji->ab',S,u@S@dag(u)).real/2
def Urot(c,t):return np.cos(t)*I2+1j*np.sin(t)*S[c]
def randomU(rng):
 v=rng.normal(size=3);v/=np.linalg.norm(v);t=rng.uniform(-.0005,.0005)
 return np.cos(t)*I2+1j*np.sin(t)*np.einsum('a,aij->ij',v,S)
def build(U,tangent=None):
 H0=3*np.eye(N,dtype=complex);Hdot=np.zeros_like(H0)
 for x,m in keys:
  i=12*idx[x];j=12*idx[nb(x,m)];sg=-1 if x[m]==shape[m]-1 else 1;r=adj(U[x,m])
  F=(g[m]-np.eye(4))/2;B=(-g[m]-np.eye(4))/2
  H0[i:i+12,j:j+12]+=sg*np.kron(F,r);H0[j:j+12,i:i+12]+=sg*np.kron(B,r.T)
  if tangent and (x,m)==tangent[:2]:
   a=1j*S[tangent[2]];v=U[x,m]@S@dag(U[x,m]);rd=np.einsum('aij,bji->ab',S,a@v-v@a).real/2
   Hdot[i:i+12,j:j+12]+=sg*np.kron(F,rd);Hdot[j:j+12,i:i+12]+=sg*np.kron(B,rd.T)
 return G[:,None]*H0,G[:,None]*Hdot
def density(P):
 return np.trace(P.reshape(V,12,V,12),axis1=1,axis2=3).diagonal().real
def maxabs(A):return float(np.max(np.abs(A),initial=0))
def projector(H):
 l,U=np.linalg.eigh(H);p=(l<0).astype(float);return l,U,p,(U*p)@dag(U)
def route(J):
 flux=np.zeros((V,4))
 for i,x in enumerate(sites):
  for j,y in enumerate(sites):
   if i>=j:continue
   z=x
   for m in range(4):
    r=(y[m]-z[m])%shape[m];r=r-shape[m] if r>shape[m]/2 else r
    for _ in range(abs(r)):
     if r>0:flux[idx[z],m]+=J[i,j];z=nb(z,m)
     else:q=nb(z,m,-1);flux[idx[q],m]-=J[i,j];z=q
   assert z==y
 div=np.array([sum(flux[idx[x],m]-flux[idx[nb(x,m,-1)],m] for m in range(4)) for x in sites])
 return flux,div
rng=np.random.default_rng(264);U={k:randomU(rng) for k in keys};tan=(sites[7],2,1)
H,Hdot=build(U,tan);assert maxabs(H-dag(H))<1e-13 and maxabs(Hdot-dag(Hdot))<1e-13
l,Q,p,P=projector(H);gap=min(abs(l));print('gap',gap)
# Loewner matrix for characteristic spectral projection; exact within same sign = 0.
dp=p[:,None]-p[None,:];delta=l[:,None]-l[None,:];L=np.divide(dp,delta,out=np.zeros_like(dp),where=dp!=0)
D=Q@(L*(dag(Q)@Hdot@Q))@dag(Q)
K=D@P-P@D; qdot=density(D)
assert maxabs(K+dag(K))<1e-12
assert maxabs(K@P-P@K-D)<1e-12
pb=P.reshape(V,12,V,12);kb=K.reshape(V,12,V,12)
J=np.zeros((V,V),float)
for i in range(V):
 for j in range(V):
  J[i,j]=(np.trace(kb[i,:,j,:]@pb[j,:,i,:]-pb[i,:,j,:]@kb[j,:,i,:])).real
flux,div=route(J)
h=1e-4;Up=dict(U);Um=dict(U)
Up[tan[:2]]=Urot(tan[2],h)@U[tan[:2]]
Um[tan[:2]]=Urot(tan[2],-h)@U[tan[:2]]
Hp,_=build(Up);Hm,_=build(Um)
assert maxabs((Hp-Hm)/(2*h)-Hdot)<1e-7
lp,Qp,pp,Pp=projector(Hp);lm,Qm,pm,Pm=projector(Hm)
fd=(Pp-Pm)/(2*h)
# Exact graph transgression identities and numerical central difference check.
print('rank',int(sum(p)),'qdot_max',maxabs(qdot),'qdot_sum',sum(qdot),
 'antisym_J',maxabs(J+J.T),'pair_sum_residual',maxabs(qdot-J.sum(axis=1)),
 'link_div_residual',maxabs(qdot-div),'projector_tangent_residual',maxabs(P@D+D@P-D),
 'Pdot_fd_max',maxabs(fd-D),'qdot_fd_max',maxabs(density(fd)-qdot))
assert maxabs(J+J.T)<1e-12 and maxabs(qdot-div)<1e-12 and abs(sum(qdot))<1e-12
assert maxabs(fd-D)<1e-7
