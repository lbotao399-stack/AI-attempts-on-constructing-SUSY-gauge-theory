from pathlib import Path
p=Path(__file__).resolve().parent
src=(p/'check_native_six_rhs.py').read_text().split('for k in (0,1,2,3):')[0]
exec(compile(src,'<frozen-six-rhs>','exec'))
exec(compile(src[src.index('def moments('):].split(' # Independent normalized')[0]+' return exact\n','<root-analytic-only>','exec'))
def mul(q,r):
 a,x=q[0],q[1:];b,y=r[0],r[1:]
 return np.r_[a*b-x@y,a*y+b*x+np.cross(x,y)]
def conj(q):return q*np.array([1,-1,-1,-1])
def quat(c,u):
 v=np.zeros(4);v[0]=(1-u*u)/(1+u*u);v[c+1]=2*u/(1+u*u);return v
def adj(v):
 a=v[0];e=v[1:];K=np.array([[0,-e[2],e[1]],[e[2],0,-e[0]],[-e[1],e[0],0]])
 return np.eye(3)+2*a*K+2*(K@K)
o=np.array([1.,0,0,0]); k=1
def zstep(x,a):return tuple((v+(a==i))%6 for i,v in enumerate(x))
r=np.broadcast_to(o,(4,N,4)).copy();r[0,xs[:,0]==1]=[0,1,0,0]
for x,a,c,u in [((0,1,0,0),2,k%3,1/(1200+100*k)),((1,0,0,0),0,(k+1)%3,k/7),((0,1,1,0),1,(k+2)%3,1/(3+k))]:
 r[a,ix(x)]=quat(c,u)
# Full genuine free intercell link, from offset +1 in x1 to -1 of neighboring cell.
e=(0,1,0,0); d=1; ne=zstep(e,d)
assert e[d]==1 and ne[d]==2 and np.array_equal(r[d,ix(e)],o)
# Six oriented native plaquettes containing target, Wilson price 1-Re.
changes=[]
for b in range(4):
 if b==d:continue
 for e0 in (e,tuple((v-(i==b))%6 for i,v in enumerate(e))):
  ac,bc=sorted((b,d)); ea=zstep(e0,ac);eb=zstep(e0,bc)
  terms=[(ac,ix(e0),False),(bc,ix(ea),False),(ac,ix(eb),True),(bc,ix(e0),True)]
  assert sum(a==d and t==ix(e) for a,t,_ in terms)==1
  changes.append(terms)
assert len(changes)==6
def pla(terms,v):
 f=o
 for a,t,c in terms:
  u=v if (a,t)==(d,ix(e)) else r[a,t]
  f=mul(f,conj(u) if c else u)
 return f[0]
# Action affine in quaternion entries. Build fixed exact stencil coordinates through basis quadratures.
s=np.array([sum(pla(terms,v) for terms in changes) for v in np.eye(4)])
Q,Qt,L,Ld=model(1)
Y=np.zeros((16,4,3,6),dtype=complex);Y[0,1,:,:3]=np.eye(3);Y[0,2,:,3:]=np.eye(3)
rhs=Qt(Y)
end=[ix(e),ix(ne)]
B0=np.zeros((N,4,3,24),dtype=complex); B0[end]=np.eye(24).reshape(2,4,3,24)
Aop=LinearOperator((N*12,N*12),matvec=lambda v:L(v.reshape(N,4,3,1)).reshape(-1),dtype=complex)
def solve(b):
 Z=[]
 for j in range(b.shape[-1]):
  q=b[...,j].reshape(-1);v,info=bicgstab(Aop,q,rtol=1e-12,atol=0,maxiter=500)
  assert info==0 and np.isfinite(v).all()
  Z.append(v.reshape(N,4,3))
 return np.stack(Z,axis=-1)
V=solve(B0);Z=solve(rhs)
erv=np.linalg.norm((L(V)-B0).reshape(-1,24),'fro');erz=np.linalg.norm((L(Z)-rhs).reshape(-1,6),'fro')
assert max(erv,erz)<7e-12
print('true native reference solve residuals Fro',erv,erz,flush=True)
K=V[end].reshape(24,24); Tb=Z[end].reshape(24,6)
Sbase=(Y-Q(Z))[0].reshape(12,6); BQ=Q(V)[0].reshape(12,24)
I24=np.eye(24)
def update(v,with_cert=False):
 r0=adj(v)-np.eye(3)
 D=np.zeros((24,24),dtype=complex)
 D[:12,12:]=np.kron(-minus[d],r0);D[12:,:12]=np.kron(-plus[d],r0.T)
 # adjoint unchanged at q=-1, but original fundamental Wilson changes sign on link.
 A=I24+np.einsum("ij,jk->ik",K,D)
 rawlog,detlog=np.linalg.slogdet(A)
 assert abs(rawlog-1)<1e-10
 F0=np.linalg.solve(A,Tb)
 if with_cert:
  Zup=Z-np.einsum('xabr,rs->xabs',V,np.einsum("ij,jk->ik",D,F0))
  full=L(Zup)-rhs
  full[end]+= (np.einsum("ij,jk->ik",D,Zup[end].reshape(24,6))).reshape(2,4,3,6)
  assert np.linalg.norm(full.reshape(-1,6),'fro')<1e-10
  assert np.linalg.matrix_rank(D,tol=1e-10)<=8
 Sm=Sbase+np.einsum("ai,ij,jb->ab",BQ,D,F0)
 S=np.empty((4,3,4,3),dtype=complex); Sm=Sm.reshape(4,3,6)
 S[:,:,1,:]=Sm[:,:,:3]; S[:,:,2,:]=Sm[:,:,3:]
 S[:,:,3,:]=np.einsum('ij,jab->iab',B,S[:,:,2,:].conjugate())
 S[:,:,0,:]=np.einsum('ij,jab->iab',B,S[:,:,1,:].conjugate())
 # true positive lift ratio, original common Wilson factor
 logw=8*s@(v-o)+detlog/2
 return logw,moments(S)

np.savez('physical_compressed.npz',V=V,Z=Z)
for name,pos,d in [('second',(3,4,3,3),1),('third',(3,4,2,3),1),('fourth',(3,4,4,3),1),('fifth',(3,3,4,5),2),('sixth',(3,3,1,1),2)]:
 E2=[ix(pos),ix(zstep(pos,d))]; B2=np.zeros(B0.shape,dtype=complex);B2[E2]=np.eye(24).reshape(2,4,3,24)
 VV=solve(B2); print('fresh',name,E2,np.linalg.norm((L(VV)-B2).reshape(-1,24),'fro'),flush=True)
 np.savez('actual_'+name+'.npz',V2=VV)
