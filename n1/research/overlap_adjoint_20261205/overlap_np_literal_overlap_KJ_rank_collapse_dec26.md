# Further source-rank reductions for full finite Wick K–bareS computation
Same research-only toron-free transverse perturbative scheme. No NP or renormalized physical current inference. Based on overlap_np_literal_overlap_KJ_linear_memory_Wick_dec26.md and root AP FFT resolvents. External P2 and all P1 source terms now O(N_quad V logV) with no O(V²) P1link loop. Internal P2 and Pf still O(V²). Full small-box validation 2³×4 y2 C2 −.005428997938123066 +1.22e−18i vs dense −.005428997938123058; external P2 −.00007843632848199923; P1 source terms exact to 10^-18.
 
**P2 rank collapse:** For highest K, K_{i,a}=K_{i,0}δ_{a0}. Ordered P2 bilinear in u,v and linear on right source. Thus Σ_{i,j} K_i P2(UX_i, UY_j) J_j = Σ_b e_0^T P2(Σ_i K_i0 UX_i, Σ_j J_jb UY_j)e_b. These directions can be complex; no conjugation, FFT and link multiplication linear. Precompute first left direction once, each v_b with one right spin column. At most four pairs rather than 36, actual J chirality only few columns.
 
**P1 source rank collapse:** each source term linear in P1link[l,0,b]. Compute weighted directions A_10,b = −12 Σ_{ij} K_i0 J_jb G Bx_i UY_j; A_01,b = +12 Σ_{ij} K_i0 J_jb G By_j UX_i (minus sign from antisymmetric B already accounted). For W1_end S1, sparse ordered triple and all-cross permutations give raw direction R_b[l_k]+=6 wt sgnπ (UX^T K)_{l_i,0}(UY^T J)_{l_j,b}; A_end,b=G R_b via FFT. Then each contribution Σ_b e_0^T I D1(A_b) I C^-1 e_b evaluated by root S1 resolvent, one column per b. All three source terms preserved separately. No numerical approximation beyond prior quadrature.
 
6⁴ y3 full original sparse code run, 8⁴ y2 newly accelerated code run launched 19:40–19:41 UTC, two BLAS threads each. These IDs refer to current compute sessions only; do not infer completion. Partial 6⁴ y3 tree .0007096499204478611, F1P0F1 −.000015178326509067599, E W1end S1 −.0000041177773551654746, F1P1F0 and reverse +.0000269757360462371, external P2 −.0000031984564719272043, F2P0F0 and reverse −.00011639944703928535. Remaining terms pending.
 
## Complete accelerated code (shape=4⁴ default, 8⁴ by substitution)
```python
import numpy as np,itertools,math
from scipy.linalg import expm
shape=(4,4,4,4)
sites=list(itertools.product(*(range(n) for n in shape))); ix={x:i for i,x in enumerate(sites)}; V=len(sites)
p=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));e3=np.eye(3);e4=np.eye(4)
G=[np.block([[z,-1j*s],[1j*s,z]])for s in p]+[np.block([[z,e2],[e2,z]])];eps=np.array([[0,1],[-1,0]]);Ci=np.block([[eps,z],[z,-eps]])
planes=list(itertools.combinations(range(4),2))
def nb(x,m,d=1):y=list(x);y[m]=(y[m]+d)%shape[m];return tuple(y)
import os, time
ch4=np.diag([1,1,-1,-1]); coords=np.array(sites);dims=np.array(shape);kp=2*np.pi*coords/dims;ap=kp+np.pi/dims
gmode=np.zeros((V,4,4),complex)
for i,k in enumerate(kp):
 w=1-np.exp(1j*k);lam=np.vdot(w,w).real
 if lam<1e-10:continue
 gmode[i]=(e4-np.outer(w,w.conj())/lam)/lam
gsite=np.fft.ifftn(gmode.reshape(*shape,4,4),axes=(0,1,2,3)).reshape(V,4,4)

gsite=gsite.real
def glookup(l,r):
 l=np.asarray(l);r=np.asarray(r);delta=(coords[l//4]-coords[r//4])%dims
 return gsite[np.ravel_multi_index(np.moveaxis(delta,-1,0),shape),l%4,r%4]
def gaugev(u):
 v=np.fft.fftn(u.reshape(*shape,4),axes=(0,1,2,3)).reshape(V,4)
 return np.fft.ifftn(np.einsum('pij,pj->pi',gmode,v).reshape(*shape,4),axes=(0,1,2,3)).reshape(-1)
def leaves(m,n):return [[(m,1),(n,1),(m,-1),(n,-1)],[(n,1),(m,-1),(n,-1),(m,1)],[(m,-1),(n,-1),(m,1),(n,1)],[(n,-1),(m,1),(n,1),(m,-1)]]
K=np.zeros(24,complex);J=np.zeros(24,complex)
for k,(m,n) in enumerate(planes):
 gg=G[m]@G[n];K[4*k]=(gg@Ci)[0,0]
 J[4*k:4*k+4]=sum((G[u]@Ci)[1,3]*(gg@G[u])[1]for u in range(4))

x=(0,0,0,0);y=(0,0,0,int(os.getenv("SEP","2")))
K0=K.reshape(6,4);J0=J.reshape(6,4)
hp=np.array([ch4@((3-np.sum(np.cos(p0)))*e4+1j*sum(np.sin(p0[m])*G[m]for m in range(4)))for p0 in ap])
evp,Up=np.linalg.eigh(hp);sp=np.sign(evp);Dp=(e4+ch4@(Up*sp[:,None,:])@Up.conj().transpose(0,2,1))/2;Ip=np.linalg.inv(Dp)
Pbare=np.einsum('p,pij->ij',np.exp(1j*ap@(np.array(x)-np.array(y)))/V,-(Ip-e4)@Ci)
M=K0@Pbare@J0.T
def linearclover(x):
 M=np.zeros((6,4*V))
 for j,(m,n) in enumerate(planes):
  for path in leaves(m,n):
   u=x
   for mu,sgn in path:
    v=nb(u,mu,sgn)
    M[j,4*ix[u if sgn==1 else v]+mu]-=sgn*.25
    u=v
 return M

LX=linearclover(x);LY=linearclover(y);UX=np.array([gaugev(f).real for f in LX]);UY=np.array([gaugev(f).real for f in LY])
Cg=LX@UY.T;mean=3*np.sum(M*Cg);print("SHAPE",shape,"sep",y[-1],"tree",mean,"collar",-.5*mean,flush=True)
def Bmat(x0,m,n):
 from collections import defaultdict
 B=defaultdict(float)
 for path in leaves(m,n):
  used=[];u=x0
  for mu,sgn in path:
   v=nb(u,mu,sgn);used.append((4*ix[u if sgn==1 else v]+mu,sgn));u=v
  for i,j in itertools.combinations(range(4),2):
   l,sl=used[i];r,sr=used[j];B[l,r]+=sl*sr/16;B[r,l]-=sl*sr/16
 data=[(l,r,w)for (l,r),w in B.items()if w]
 return tuple(np.array([q[i] for q in data],dtype=int if i<2 else float)for i in range(3))
def BG(B,l,m):
 r,s,w=B
 return np.sum(glookup(np.asarray(l)[...,None],r)*glookup(np.asarray(m)[...,None],s)*w,axis=-1)
def Bapply(B,u):
 r,s,w=B;v=np.zeros(4*V,dtype=complex);np.add.at(v,r,w*u[s]);return gaugev(v)
levi=np.zeros((3,3,3))
for a,b,c0 in itertools.permutations(range(3)):
 levi[a,b,c0]=(-1)**((a>b)+(a>c0)+(b>c0))
Bx=[Bmat(x,m,n)for m,n in planes];By=[Bmat(y,m,n)for m,n in planes]


C11=np.array([[4*np.sum(h[2]*BG(j,h[0],h[1]))for j in By]for h in Bx]);c11=3*np.sum(C11*M);print("F1P0F1",c11,flush=True)

# P1 assembly as combined directional reads; K highest row0.
cx=UX.T@K0;cy=UY.T@J0
perms=list(itertools.permutations(range(3)))
raw=np.zeros((4,4*V),complex)
for u0 in sites:
 for m,n in planes:
  used=[];u=u0
  for mu,sgn in leaves(m,n)[0]:
   v=nb(u,mu,sgn);used.append((4*ix[u if sgn==1 else v]+mu,sgn));u=v
  for i,j,k in itertools.combinations(range(4),3):
   ls=[used[i][0],used[j][0],used[k][0]];weight=-.5*used[i][1]*used[j][1]*used[k][1]
   for pi in perms:
    raw[:,ls[pi[2]]]+=6*weight*levi[pi]*cx[ls[pi[0]],0]*cy[ls[pi[1]]]
Aend=np.array([gaugev(f)for f in raw])
A10=np.zeros_like(Aend);A01=A10.copy()
for i in range(6):
 for j in range(6):
  co=K0[i,0]*J0[j]
  A10+=-12*co[:,None]*Bapply(Bx[i],UY[j])[None,:]
  A01+=12*co[:,None]*Bapply(By[j],UX[i])[None,:]
# root resolvent columns (temporarily grid-shaped spin arrays)
coords_grid=np.stack(np.indices(shape),axis=-1);kp_grid=2*np.pi*coords_grid/dims;ap_grid=kp_grid+np.pi/dims;tw=np.exp(1j*np.pi*np.sum(coords_grid/dims,axis=-1));h=np.einsum('...,...ij->...ij',(3-np.sum(np.cos(ap_grid),axis=-1)),np.broadcast_to(ch4,shape+(4,4))).astype(complex)
for mu in range(4):h+=1j*np.sin(ap_grid[...,mu])[...,None,None]*(ch4@G[mu])
omega=np.sqrt((3-np.sum(np.cos(ap_grid),axis=-1))**2+np.sum(np.sin(ap_grid)**2,axis=-1));D=(e4+ch4@h/omega[...,None,None])/2;Di=np.linalg.inv(D)
assert np.min(omega)>=1-1e-12
axes=(0,1,2,3)
def mul(M,v):return np.einsum('...ij,...jk->...ik',M,v,optimize=True)
def fftop(M,v):
 w=np.fft.fftn(v/tw[...,None,None],axes=axes);return np.fft.ifftn(mul(M,w),axes=axes)*tw[...,None,None]
def inv(v):return fftop(Di,v)
fs=[];bs=[]
for mu in range(4):
 f=np.ones(shape);b=np.ones(shape);sl=[slice(None)]*4;sl[mu]=-1;f[tuple(sl)]=-1;sl[mu]=0;b[tuple(sl)]=-1;fs.append(f);bs.append(b)
cf=[ch4@(g-e4)/2 for g in G];cb=[ch4@(g+e4)/2 for g in G]
def Hfield(A,v,odd=True):
 out=np.zeros_like(v)
 for mu in range(4):
  f=np.roll(v,-1,axis=mu)*(fs[mu]*A[...,mu])[...,None,None]
  b=np.roll(v,1,axis=mu)*(bs[mu]*np.roll(A[...,mu],1,axis=mu))[...,None,None]
  out+=cf[mu]@f+(cb[mu]@b if odd else -cb[mu]@b)
 return out
init=np.zeros(shape+(4,4),complex);init[y]=Ci;right=inv(init)
Nquad=int(os.getenv("QUAD","128"))
# Theta quadrature is periodic with period pi for the transformed derivative integrands.
def make_M(theta):
 co=np.cos(theta);si=np.sin(theta);return (co*h+1j*si*e4)/(omega[...,None,None]**2*co**2+si**2)
theta=-np.pi/2+np.pi*(np.arange(Nquad)+.5)/Nquad
ms=[make_M(t) for t in theta]
def S1(A,v):
 out=np.zeros_like(v)
 for M in ms:out-=fftop(M,Hfield(A,fftop(M,v)))
 return out/Nquad
def S2(u,v,X):
 out=np.zeros_like(X)
 for t,M in zip(theta,ms):
  r=fftop(M,X)
  out+=np.cos(t)*fftop(M,Hfield(v,fftop(M,Hfield(u,r))))-fftop(M,Hfield(u*v/2,r,False))
 return out/Nquad
def D1(A,v):return ch4@S1(A,v)/2


def P1weighted(fields):
 return sum(inv(D1(A.reshape(*shape,4),right[...,b:b+1]))[x][0,0]for b,A in enumerate(fields)if np.linalg.norm(A)>1e-14)
EWS=P1weighted(Aend);cross10=P1weighted(A10);cross01=P1weighted(A01)
print("P1 end S1, F1P1F0, F0P1F1",EWS,cross10,cross01,flush=True)
# External P2 bilinearity + fixed highest K spin row, rank collapse:
# Σ_i,j K_i P2(UX_i, UY_j) J_j = Σ_b e0^T P2(Σ_i K_i0 UX_i, Σ_j J_jb UY_j) e_b.
assert np.linalg.norm(K0[:,1:])<1e-13
u=(K0[:,0]@UX).reshape(*shape,4);p1u=inv(D1(u,right));cross02=0j
for b in range(4):
 v=(J0[:,b]@UY).reshape(*shape,4)
 if np.linalg.norm(v)<1e-13:continue
 r=right[...,b:b+1];p1=p1u[...,b:b+1]
 P2=inv(ch4@S2(u,v,r)/2-D1(v,p1))[x]
 cross02+=6*P2[0,0]
print("external P2",cross02,flush=True)
def pathlinks(x0,path):
 out=[]
 for mu,sgn in path:
  v=nb(x0,mu,sgn);out.append((4*ix[x0 if sgn==1 else v]+mu,sgn));x0=v
 return out
def monomials(ls,n):
 for ids in itertools.combinations_with_replacement(range(len(ls)),n):
  fac=math.prod(ls[i][1] for i in ids)/math.prod(math.factorial(ids.count(i)) for i in set(ids))
  yield [ls[i][0] for i in ids],fac
tb=1j*p/2
def tprod(cs):
 q=e2
 for c in cs:q=q@tb[c]
 return q
# cubic curvature: E[d_v F2^a], scalar by SU2; trace along monomial 
c3slot=[]
for i in range(3):
 val=0.
 for b in range(3):
  cs=[b]*3;cs[i]=0
  q=tprod(cs);val+=(1j*np.trace(p[0]@(q-q.conj().T))/8).real
 c3slot.append(val)
def f2read(x0,v,k):
 val=0.
 for path in leaves(*planes[k]):
  for ls,fac in monomials(pathlinks(x0,path),3):
   for i in range(3):
    j,k2=[j for j in range(3) if i!=j]
    val+=fac*c3slot[i]*v[ls[i]]*glookup(ls[j],ls[k2])
 return val
c20=3*sum(M[i,j]*f2read(x,UY[j],i)for i in range(6)for j in range(6))
c02source=3*sum(M[i,j]*f2read(y,UX[i],j)for i in range(6)for j in range(6))
print("F2P0F0, F0P0F2",c20,c02source)

def momentumInternal():
 coords=np.array(sites);dims=np.array(shape);kp=2*np.pi*coords/dims
 ap=kp+np.pi/dims
 hp=np.array([ch4@((3-np.sum(np.cos(p0)))*e4+1j*sum(np.sin(p0[m])*G[m]for m in range(4)))for p0 in ap])
 evp,Up=np.linalg.eigh(hp);sp=np.sign(evp);Dp=(e4+ch4@(Up*sp[:,None,:])@Up.conj().transpose(0,2,1))/2
 Ip=np.linalg.inv(Dp);out=np.zeros((V,4,4),complex)
 for ik,k in enumerate(kp):
  w=1-np.exp(1j*k);lam=np.vdot(w,w).real
  if lam<1e-10:continue
  gam=(e4-np.outer(w,w.conj())/lam)/lam
  le,ve=np.linalg.eigh(gam)
  shift=np.ravel_multi_index(((coords+coords[ik])%dims).T,shape)
  for b in range(4):
   if le[b]<1e-10:continue
   a=ve[:,b]*np.sqrt(le[b]/V)
   # H_u from p -> p+k. H_v from p+k -> p; Hermitian for real A, conjugate modes
   h=sum(a[m]*ch4@((G[m]-e4)[None,:,:]*np.exp(1j*ap[:,m])[:,None,None]+(G[m]+e4)[None,:,:]*np.exp(-1j*(ap[:,m]+k[m]))[:,None,None])/2 for m in range(4))
   he=Up[shift].conj().transpose(0,2,1)@h@Up
   hve=-he.conj().transpose(0,2,1)
   gap=evp[shift,:,None]-evp[:,None,:];sd=sp[shift,:,None]-sp[:,None,:];off=sd!=0
   su=np.zeros_like(he);su[off]=sd[off]*he[off]/gap[off];sv=-su.conj().transpose(0,2,1)
   h2=sum((abs(a[m])**2/2)*ch4@((G[m]-e4)[None,:,:]*np.exp(1j*ap[:,m])[:,None,None]+(-G[m]-e4)[None,:,:]*np.exp(-1j*ap[:,m])[:,None,None])/2 for m in range(4))
   h2e=Up.conj().transpose(0,2,1)@h2@Up
   gap0=evp[:,:,None]-evp[:,None,:];sd0=sp[:,:,None]-sp[:,None,:];off0=sd0!=0
   s2=np.zeros_like(h2e);s2[~off0]=-(sv@su)[~off0]/(sp[:,:,None]+sp[:,None,:])[~off0]
   # ordered v then u: H_v S_u−S_v H_u
   s2[off0]=(sd0*h2e-(hve@su-sv@he))[off0]/gap0[off0]
   du=ch4@Up[shift]@su@Up.conj().transpose(0,2,1)/2
   dv=ch4@Up@sv@Up[shift].conj().transpose(0,2,1)/2
   d2=ch4@Up@s2@Up.conj().transpose(0,2,1)/2
   out+=((Ip@d2@Ip-Ip@dv@Ip[shift]@du@Ip)@Ci)
 # Fourier x-y
 pp=-2*np.einsum('p,pij->ij',np.exp(1j*ap@(np.array(x)-np.array(y)))/V,out)
 return pp
p2avg=momentumInternal();internal=3*np.sum(Cg*(K0@p2avg@J0.T));print("internal P2",internal,flush=True)
triples=[]
for u0 in sites:
 for m,n in planes:
  ls=pathlinks(u0,leaves(m,n)[0])
  for ids in itertools.combinations(range(4),3):
   triples.append(([ls[i][0] for i in ids],-.5*math.prod(ls[i][1] for i in ids)))

tri=np.array([ls for ls,wt in triples]);wt=np.array([wt for ls,wt in triples]);Wsource=0j
for perm in perms:
 i,j,k=tri[:,perm].T
 bx=np.array([BG(b,i,j)for b in Bx]);by=np.array([BG(b,i,j)for b in By])
 Wsource+=6*levi[perm]*np.sum(wt*(np.einsum('pt,pq,qt->t',bx,M,UY[:,k])+np.einsum('pt,pq,qt->t',UX[:,k],M,by)))
print("W1 source S1",Wsource,flush=True)
slots4=[]
for i,j in itertools.permutations(range(4),2):
 ct=0.
 for b in range(3):
  cs=[b]*4;cs[i]=cs[j]=0;ct+=-2*np.trace(tprod(cs)).real
 slots4.append((i,j,[k for k in range(4)if k not in (i,j)],ct))


# Wilson Hessian translational stencil: calculate at origin, then multiply all translated source rows.
from collections import defaultdict
Hlocal=defaultdict(float);origin=(0,0,0,0)
for m,n in planes:
 for ls,fac in monomials(pathlinks(origin,leaves(m,n)[0]),4):
  for i,j,(k,l),ct in slots4:
   li,lj=ls[i],ls[j];key=(li%4,lj%4,tuple((coords[lj//4]-coords[li//4])%dims))
   Hlocal[key]+=fac*ct*glookup(ls[k],ls[l])
WM=np.zeros((6,6))
for (m,n,dlt),weight in Hlocal.items():
 shift=np.ravel_multi_index(((coords+np.array(dlt))%dims).T,shape)
 WM+=weight*UX[:,m::4]@UY[:,4*shift+n].T
wilson=-3*np.sum(M*WM);haar=-.5*np.sum(M*(UX@UY.T))
print("norm Wilson Haar",wilson,haar,flush=True)
# FP: linear site-incidence Q1=-d_l^T u_l s_l/2; Q2 mixed d_l^T u_lv_l d_l/6.
w=1-np.exp(1j*kp);lam=np.sum(abs(w)**2,axis=-1);ghost=np.zeros(V);ghost[lam>1e-12]=1/lam[lam>1e-12]
gg=np.fft.ifftn(ghost.reshape(shape)).real.reshape(-1)
def ggshift(delta):return gg[np.ravel_multi_index((coords+np.array(delta))%dims .T,shape)] if False else gg[np.ravel_multi_index(((coords+np.array(delta))%dims).T,shape)]
unit=np.eye(4,dtype=int)
FPmat=np.zeros((6,6),complex)
for m in range(4):
 FPmat+=(-2/6)*(2*gg[0]-2*gg[ix[tuple(unit[m])]])*(UX[:,m::4]@UY[:,m::4].T)
 for n in range(4):
  # s_l^T G d_r, x-y=d. other factor s_r^T G d_l evaluated at -d.
  a0=ggshift([0]*4)+ggshift(unit[m])-ggshift(-unit[n])-ggshift(unit[m]-unit[n])
  # by kernel symmetry s_r^T G d_l = d_l^T G s_r = G(d)+G(d-en)-G(d+em)-G(d+em-en)
  b0=ggshift([0]*4)+ggshift(-unit[n])-ggshift(unit[m])-ggshift(unit[m]-unit[n])
  kern=(a0*b0).reshape(shape)
  B=np.fft.ifftn(np.fft.fftn(kern)*np.fft.fftn(UY[:,n::4].reshape(6,*shape),axes=(1,2,3,4)),axes=(1,2,3,4)).reshape(6,V)
  FPmat+=.5*UX[:,m::4]@B.T
fp=3*np.sum(M*FPmat);print("norm FP",fp,flush=True)
# S1 gradient finite pair types: B_u[l,m] field by anchor x and displacement delta.
# Tr B_u*(G B_v G^T)=sum_type,type' b_u(x)b_v(y) G_{mu,rho}(x-y) G_{nu,sigma}(x-y+delta-delta').
groups={}
for i in range(3):
 j,k=(i+1)%3,(i+2)%3
 for la,lb,lz,w0 in zip(tri[:,j],tri[:,k],tri[:,i],wt/2):
  for l,m,sgn in [(la,lb,1),(lb,la,-1)]:
   delta=tuple((coords[m//4]-coords[l//4])%dims);key=(l%4,m%4,delta)
   if key not in groups:groups[key]=[np.zeros((6,V)),np.zeros((6,V))]
   groups[key][0][:,l//4]+=sgn*w0*UX[:,lz]
   groups[key][1][:,l//4]+=sgn*w0*UY[:,lz]
groupfft={k:(np.fft.fftn(a.reshape(6,*shape),axes=(1,2,3,4)).reshape(6,V),np.fft.fftn(b.reshape(6,*shape),axes=(1,2,3,4)).reshape(6,V))for k,(a,b) in groups.items()}
SSmat=np.zeros((6,6),complex)
for (m,n,dlt),(Ahat,_) in groupfft.items():
 for (r,s,dl2),(_,Bhat) in groupfft.items():
  shift=np.ravel_multi_index(((coords+np.array(dlt)-np.array(dl2))%dims).T,shape)
  ker=gsite[:,m,r]*gsite[shift,n,s];kh=np.fft.fftn(ker.reshape(shape)).reshape(V)
  SSmat+=Ahat.conj()@(Bhat*kh).T/V
ssnorm=12*np.sum(M*SSmat);print("norm S1²",ssnorm,"pair types",len(groups),flush=True)
# Pf Hess uses momentum diagonal trace. Rank-decompose M to reduce 36 directions to <=4.
# Q_p=U_p† D_p^-1 Gamma5 U_p/2, h matrices for AP p→p+k.
Q=Up.conj().transpose(0,2,1)@Ip@ch4@Up/2
gap0=evp[:,:,None]-evp[:,None,:];sd0=sp[:,:,None]-sp[:,None,:];op0=sd0!=0;den0=sp[:,:,None]+sp[:,None,:]
def pfhess_fft(u,v):
 uf=np.fft.fftn(u.reshape(*shape,4),axes=(0,1,2,3)).reshape(V,4)/V
 vf=np.fft.fftn(v.reshape(*shape,4),axes=(0,1,2,3)).reshape(V,4)/V
 # mixed H2 coefficient = spatial mean u_mu*v_mu, not conjugated.
 meanUV=np.mean((u*v).reshape(V,4),axis=0)
 h2=sum(meanUV[m]*ch4@((G[m]-e4)[None,:,:]*np.exp(1j*ap[:,m])[:,None,None]+(-G[m]-e4)[None,:,:]*np.exp(-1j*ap[:,m])[:,None,None])/2 for m in range(4))
 h2=Up.conj().transpose(0,2,1)@h2@Up
 prod=np.zeros_like(h2);comm=prod.copy();term2=0j
 for ik,k in enumerate(kp):
  shift=np.ravel_multi_index(((coords+coords[ik])%dims).T,shape);neg=ix[tuple((-coords[ik])%dims)]
  # Forward and reverse vertices, no complex conjugation on external amplitudes.
  vertex=[ch4@((G[m]-e4)[None,:,:]*np.exp(1j*ap[:,m])[:,None,None]+(G[m]+e4)[None,:,:]*np.exp(-1j*(ap[:,m]+k[m]))[:,None,None])/2 for m in range(4)]
  evert=[Up[shift].conj().transpose(0,2,1)@h@Up for h in vertex]
  hu=sum(uf[ik,m]*evert[m]for m in range(4));hv=sum(vf[ik,m]*evert[m]for m in range(4))
  rev=[-h.conj().transpose(0,2,1)for h in evert]
  bu=sum(uf[neg,m]*rev[m]for m in range(4));bv=sum(vf[neg,m]*rev[m]for m in range(4))
  gap=evp[shift,:,None]-evp[:,None,:];sd=sp[shift,:,None]-sp[:,None,:];op=sd!=0;di=np.zeros_like(gap);di[op]=sd[op]/gap[op]
  su=di*hu;sv=di*hv;tu=di.transpose(0,2,1)*bu;tv=di.transpose(0,2,1)*bv
  prod+=tv@su+tu@sv
  comm+=bv@su+bu@sv-tv@hu-tu@hv
  term2+=np.trace(Q@tv@Q[shift]@su,axis1=1,axis2=2).sum()
 s2=np.zeros_like(h2);s2[~op0]=-prod[~op0]/den0[~op0];s2[op0]=(sd0*h2-comm)[op0]/gap0[op0]
 return -(np.einsum('pab,pba->',Q,s2)-term2)
uu,ss,vv=np.linalg.svd(M,full_matrices=False);pf=0j
for i,s0 in enumerate(ss):
 if s0<1e-14:continue
 pf+=3*s0*pfhess_fft(uu[:,i]@UX,vv[i]@UY)
print("norm Pf",pf,flush=True)
TOTAL=c11+cross10+cross01+cross02+internal+c20+c02source-EWS-Wsource+wilson+haar+fp+ssnorm+pf
print("TOTAL",TOTAL,"tree",mean,"collar",-.5*mean,flush=True)

```

## 6⁴ y3 complete after prior checkpoint
C2 effective beta **−.00040199813516816397 +5.92760e−19 i**, tree +.0007096499204478611, collar slope −.00035482496022393054 κ. r⁷ C2 -0.8791699216127746; ratio C2/tree -0.5664738677268679. F1P0F1 −.000015178326509067599, contribution −E W1end S1 +.0000041177773551654746, F1P1F0 and reverse +.0000269757360462371, external P2 −.0000031984564719272043, F2P0F0 and reverse −.00011639944703928535, internal P2 −.0003130124139691387, −W1 source S1 −.000053811980476405907. Normalization Wilson +.00010828314950393661, Haar −.00000803531457364092, FP −.000004626430215974503, S1² +.000049460464049486355, Pf +.000012850818125498897. Compared to 6⁴ y2, r⁷ rescaled coefficient remains strongly separation/period dependent (r/N=.5 vs .333). No convergence claim.

## 8⁴ y2 checkpoint (partial; no total)
Run running internal P2 at latest poll; tree .0031944389880781236, F1P0F1 −.00023381758284610175, W1end S1 +.00042646947060360563, F1P1F0 +.00044312922561553586, reverse +.00045591706220196213, external P2 −.00004835238888778553, F2P0F0 and reverse −.0005292324479474736. Internal P2 and all normalization pending. Do not extrapolate partial total.

## Additional isotropic internal P2 orbit reduction
At isotropic all-axis AP spin and periodic gauge with full nonzero-mode covariance, all four axes signed permutations are symmetries. Remove final C^-1 from the spin-only internal P2 momentum block B(p). The averaged inverse-Dirac correction transforms covariantly B(Tp)=U_T B(p) U_T^-1 under Pin/Spin conjugation with U_T Γ_μ U_T^-1=s_μ Γ_{πμ}. In orientation-reversing case Γ5 and H_W change sign, as does sign(H_W), leaving D=(1+Γ5 sign(H_W))/2 covariant. Gauge link phase transforms under reflected anchoring but complete k covariance sum (toron excluded invariantly) is invariant. No physical symmetry beyond finite regulator needed.
Compute representative p index from sorted min(n_μ,N−1−n_μ) (AP sign inversion), #orbits binomial(N/2+3,4): N4→5, N6→15, N8→35. For each fixed representative p, vectorize all k, polarizations, AP shifted free blocks. Sum ordered S2 products over k before solving fixed external sign gaps; B(p)=-2(I_p Γ5 U_p/2)(ΣS2−ΣS_v Q_{p+k} S_u)(U_p† I_p). Reconstruct arbitrary p via Clifford basis coefficients tr(B γ_{subset}†)/4, signed/permuted generator product, then multiply final Ci and Fourier sum. Complexity O(#orbits V) instead of O(V²) for this component. Independent 4⁴ y2 direct full block match 8.67e−18, original full C2 unchanged at −.005324667413960988. Need use isotropic shapes only. Code follows; append to previous complete script for check, or replace 'p2avg=momentumInternal()' by 'p2avg=momentumInternalOrbit()' after defining function.
```python

# Independent orbit-reduced internal P2 (isotropic lengths only)
def momentumInternalOrbit():
 assert len(set(shape))==1
 n=shape[0]
 # precompute gauge eig polarizations and free spin matrices
 le,ve=np.linalg.eigh(gmode)
 Q=Up.conj().transpose(0,2,1)@Ip@ch4@Up/2
 keys={tuple(sorted(min(x,n-1-x)for x in c))for c in sites}
 reps={};e4c=e4.astype(complex)
 basis=[e4c]+[math.prod([])*e4c] if False else []
 subsets=[s for k in range(5)for s in itertools.combinations(range(4),k)]
 for s0 in subsets:
  b=e4c
  for m in s0:b=b@G[m]
  basis.append(b)
 basis=np.array(basis)
 for key in sorted(keys):
  p0=ix[key];shift=np.ravel_multi_index(((coords+coords[p0])%dims).T,shape)
  # vertex forward p0→p0+k, before color polarization.
  verts=[Up[shift].conj().transpose(0,2,1)@ch4@((G[m]-e4)[None,:,:]*np.exp(1j*ap[p0,m])+(G[m]+e4)[None,:,:]*np.exp(-1j*(ap[p0,m]+kp[:,m]))[:,None,None])/2@Up[p0] for m in range(4)]
  gap=evp[shift,:,None]-evp[p0,None,:];sd=sp[shift,:,None]-sp[p0,None,:];di=np.zeros_like(gap);mask=sd!=0;di[mask]=sd[mask]/gap[mask]
  sumS2=np.zeros((4,4),complex);sumInv=np.zeros_like(sumS2)
  gap0=evp[p0,:,None]-evp[p0,None,:];sd0=sp[p0,:,None]-sp[p0,None,:];op=sd0!=0;den=sp[p0,:,None]+sp[p0,None,:]
  for b in range(4):
   a=ve[:,:,b]*np.sqrt(np.maximum(le[:,b],0)/V)[:,None]
   hu=sum(a[:,m,None,None]*verts[m]for m in range(4));hv=-hu.conj().transpose(0,2,1)
   su=di*hu;sv=-su.conj().transpose(0,2,1)
   # sum over gauge modes now before S2 solve, because external spin momentum fixed.
   h2=Up[p0].conj().T@sum(np.sum(abs(a[:,m])**2)/2*ch4@((G[m]-e4)*np.exp(1j*ap[p0,m])+(-G[m]-e4)*np.exp(-1j*ap[p0,m]))/2 for m in range(4))@Up[p0]
   prod=np.sum(sv@su,axis=0);comm=np.sum(hv@su-sv@hu,axis=0)
   s2=np.zeros_like(h2);s2[~op]=-prod[~op]/den[~op];s2[op]=(sd0*h2-comm)[op]/gap0[op]
   sumS2+=s2;sumInv+=np.sum(sv@Q[shift]@su,axis=0)
  # B(p)=P2 pre-Ci, color sum -2 retained
  B=-2*(Ip[p0]@ch4@Up[p0]/2)@(sumS2-sumInv)@(Up[p0].conj().T@Ip[p0])
  reps[key]=np.array([np.trace(b.conj().T@B)/4 for b in basis])
 # reconstruct by signed permutation of gamma basis
 out=np.zeros((V,4,4),complex)
 from collections import defaultdict
 for jp,c in enumerate(sites):
  key=tuple(sorted(min(x,n-1-x)for x in c));pool=defaultdict(list)
  for j,v in enumerate(c):pool[min(v,n-1-v)].append(j)
  perm=[pool[v].pop()for v in key];ss1=[1 if c[j]<n//2 else -1 for j in perm]
  bb=np.zeros((4,4),complex)
  for subset,coef in zip(subsets,reps[key]):
   b=e4c
   for m in subset:b=b@(ss1[m]*G[perm[m]])
   bb+=coef*b
  out[jp]=bb@Ci
 pp=np.einsum('p,pij->ij',np.exp(1j*ap@(np.array(x)-np.array(y)))/V,out)
 print("internal orbit representatives",len(keys),"vs",V,flush=True)
 return pp
mpOrbit=momentumInternalOrbit()
print("orbit-vs-direct internal P2 block",np.max(abs(mpOrbit-p2avg)),flush=True)

```

## Further isotropic Pf Hessian orbit reduction
Gauge momenta k periodic, orbit key sorted min(n_μ,N−n_μ), N4→15, N8→70. Compute kernel L_{μν}(k) for unit u(k)_μ and v(−k)_ν directly via spin loop: H2 mean contribution diagonal from local u_mu*v_mu; ordered S2 same/opposite-gap products for k and −k; inverse trace product counted once (cyclic mixed Hessian). Under signed permutation T mapping rep k→k', anchored Fourier link rotation R_{πμ,μ}=+1 for positive axis, −exp(i k'_{πμ}) for reflected axis (reflection shifts anchor by −one link). Thus u(k')=R u(k), v(−k')=R* v(−k), L(k')=R* L(k) R^T. No gauge conjugation of source amplitudes; final bilinear Σ_k u(k)^T L(k)v(−k). Gauge harmonic mode included here only as zero external directions; actual G projects it out. Existing normalized source directions Fourier all k and rank decomposition. Independent 4⁴ full direct Pf +.00014358134590310032, orbit +.0001435813459031013, difference9.76e−19. Code follows. This reduces repeated loop momentum work and enables reuse kernel between separations at same shape.
```python

def pfKernelOrbit():
 assert len(set(shape))==1
 n=shape[0]
 keys={tuple(sorted(min(x,n-x)for x in c))for c in sites}
 kernels={}
 # H2 mean term for any k and equal direction indices.
 hzero=np.zeros(4,complex)
 for m in range(4):
  h2=ch4@((G[m]-e4)[None,:,:]*np.exp(1j*ap[:,m])[:,None,None]+(-G[m]-e4)[None,:,:]*np.exp(-1j*ap[:,m])[:,None,None])/2
  h2=Up.conj().transpose(0,2,1)@h2@Up
  s2=np.zeros_like(h2);s2[op0]=(sd0*h2)[op0]/gap0[op0]
  hzero[m]=-np.einsum('pab,pba->',Q,s2)
 def data(ik):
  k=kp[ik];sh=np.ravel_multi_index(((coords+coords[ik])%dims).T,shape)
  he=[Up[sh].conj().transpose(0,2,1)@ch4@((G[m]-e4)[None,:,:]*np.exp(1j*ap[:,m])[:,None,None]+(G[m]+e4)[None,:,:]*np.exp(-1j*(ap[:,m]+k[m]))[:,None,None])/2@Up for m in range(4)]
  gap=evp[sh,:,None]-evp[:,None,:];sd=sp[sh,:,None]-sp[:,None,:];off=sd!=0;di=np.zeros_like(gap);di[off]=sd[off]/gap[off]
  se=[di*h for h in he]
  return sh,he,se
 def contribution(ik,mu,nu,dat,term2=True):
  sh,he,se=dat
  hu=he[mu];su=se[mu];bv=-he[nu].conj().transpose(0,2,1);tv=-se[nu].conj().transpose(0,2,1)
  prod=tv@su;comm=bv@su-tv@hu
  s2=np.zeros_like(prod);s2[~op0]=-prod[~op0]/den0[~op0];s2[op0]=-comm[op0]/gap0[op0]
  res=-np.einsum('pab,pba->',Q,s2)
  if term2:res+=np.trace(Q@tv@Q[sh]@su,axis1=1,axis2=2).sum()
  return res
 for key in sorted(keys):
  ik=ix[key];ikneg=ix[tuple((-np.array(key))%n)]
  dat=data(ik);datn=data(ikneg)
  L=np.zeros((4,4),complex)
  for mu in range(4):
   for nu in range(4):L[mu,nu]=(hzero[mu] if mu==nu else 0)+contribution(ik,mu,nu,dat,True)+contribution(ikneg,nu,mu,datn,False)
  kernels[key]=L
 # Each anchored link covariant under reflected shift by −one site: Rνμ=−exp(ik'ν).
 out=np.zeros((V,4,4),complex)
 from collections import defaultdict
 for i,c in enumerate(sites):
  key=tuple(sorted(min(x,n-x)for x in c));pool=defaultdict(list)
  for j,v in enumerate(c):pool[min(v,n-v)].append(j)
  perm=[pool[v].pop()for v in key];R=np.zeros((4,4),complex)
  for m,j in enumerate(perm):R[j,m]=1 if c[j]<=n//2 else -np.exp(1j*kp[i,j])
  out[i]=R.conj()@kernels[key]@R.T
 print("Pf gauge momentum representatives",len(keys),"vs",V,flush=True)
 return out
Pfk=pfKernelOrbit()
def pfhessOrbit(u,v):
 uf=np.fft.fftn(u.reshape(*shape,4),axes=(0,1,2,3)).reshape(V,4)/V
 vf=np.fft.fftn(v.reshape(*shape,4),axes=(0,1,2,3)).reshape(V,4)/V
 neg=np.ravel_multi_index(((-coords)%dims).T,shape)
 return np.einsum('pa,pab,pb->',uf,Pfk,vf[neg])
pf2=0j
for i,s0 in enumerate(ss):
 if s0>1e-14:pf2+=3*s0*pfhessOrbit(uu[:,i]@UX,vv[i]@UY)
print("Pf orbit crosscheck",pf2,pf,abs(pf2-pf),flush=True)

```

8⁴ y3 orbit internal partial (run): tree .00021323731142282537, F1P0F1 −.00000535722716508595, W1end S1 +.000007996605706384496, F1P1F0 +.000024466500441060322, reverse +.000024874115898488004, external P2 −.000004715921111412628, F2P0F0 and reverse −.0000353276756072699, internal P2 −.0000991957869884991. Normals pending; no total.

19:47–19:48 UTC checkpoint: old 8⁴ y2 direct internal run stopped voluntarily (exit130) because independently validated orbit algorithm eliminates redundant expensive V² loop. Restart run with both orbit reductions, no partial scalar carried forward. y3 run (internal orbit, direct Pf) and y4 run (both orbits) active. Full code assembly: use prior complete rank-collapse script; replace p2avg=momentumInternal() with internalOrbit function definition plus p2avg=momentumInternalOrbit(); before 'uu,ss,vv=np.linalg.svd(M,full_matrices=False);pf=0j' insert Pf kernel orbit function definitions and Pfk initialization, replace pf+=3*s0*pfhess_fft(...) with pf+=3*s0*pfhessOrbit(...). Preserve all independent regression code only for validation, not production. Actual 8⁴ y3/y4 source and internal terms done; normalization pending. No final coefficients yet for 8⁴.

## 8⁴ y4 COMPLETE, both orbit reductions
Effective-beta C2 **−.000039756183899705316 −5.33163e−19 i**, tree +.000060386466017293345, bare collar slope −.000030193233008646673 κ. r⁷ C2 -0.6513653170127719, ratio C2/tree -0.6583624861955. F1P0F1 −.0000006301375825454948; −W1end S1 +.000001368308402627928; F1P1F0 and reverse +.000002330894957450257; external P2 −.00000042712595459349807; F2P0F0 and reverse −.00001000440996134233; internal P2 −.00003171134200823904 (35 AP orbit reps); −W1 source S1 −.000007527917225495261. Norm Wilson +.000008597288350244932, Haar +.00000024566761256629136, FP +.00000026076334000007613, S1² +.0000043567734246208, Pf +.0000010585677488920886 (70 gauge orbit reps). Run complete. 

## 8⁴ y3 COMPLETE (internal orbit, independent direct Pf)
Effective-beta C2 **−.00010880958967983302 −6.22827e−19 i**, tree +.00021323731142282537, bare collar slope −.00010661865571141269 κ. r⁷ C2 -0.23796657262979481, C2/tree -0.5102746276146577. Earlier partial source/internal table retained above; W1 source S1 +.0000175421594521834 (contribution minus). Norm Wilson +.00002616028849509839, Haar +.00000738682292779359, FP +.000005255462760862023, S1² +.000004540520258836509, direct Pf +.000003969751176133547. Run complete.

## 8⁴ y2 COMPLETE (both orbit reductions, independent restart)
Effective-beta C2 **−.0012436341758622306 +8.16432e−19 i**, tree +.0031944389880781236, bare collar slope −.0015972194940390618 κ. r⁷ C2 -0.1591851745103655, C2/tree -0.38931223307239954. Recomputed all previous source scalars bitwise: F1P0F1 −.00023381758284610175, −W1end S1 −.00042646947060360563, F1P1F0 +.00044312922561553586, reverse +.00045591706220196213, external P2 −.00004835238888778553, F2P0F0 and reverse −.0005292324479474736; internal P2 −.001035513224360452 (35 AP reps), −W1 source S1 +.00018202450787327857. Norm Wilson +.00038066394334984203, Haar +.00013073546057530287, FP +.00009008807223069169, S1² −.00016289971402061058, Pf +.000039324828904658865 (70 gauge reps). Run complete. All three 8⁴ calculations now complete, no outstanding compute sessions from this lane.

## Fixed separation vs period and fixed relative separation
At r=2, N4,6,8 isotropic C2 rescaled by r⁷: −.681557429, −.1922506435, −.1591851745, respectively. Finite-volume effect decreasing but far from proof of convergence. At r=3, N6 and N8: -0.8791699216127746, -0.23796657262979481. At r/N=.5, N4,6,8 rescaled approximately −.68156, −.87917, −.6513653. Strong finite-period and tree artifacts remain. The proper continuum limit requires r→∞ with r/N→0 (plus current operator matching, regulator and toron treatment), not fixed ratio. No NP or physical coefficient claim follows from this finite series. 
