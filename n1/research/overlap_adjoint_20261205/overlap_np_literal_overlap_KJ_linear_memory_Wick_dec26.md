# Full deterministic finite Wick K–bareS with no dense covariance or fermion matrices
Research-only. Same harmonic-free toron-projected perturbation scheme, all-axis AP fermion spin, periodic gauge, bare K and S rows as earlier. This is not matched physical current, not interacting gauge integral, not continuum or NP coefficient. External P2 root resolvent quadrature (128 equally spaced midpoint θ), independently matched dense; all other terms finite exact Wick sums evaluated floating-point.
 
## Scaling and identities
Gauge covariance G_{μν}(x−y) via inverse FFT, compact O(V); nonzero mode (I−ww†/|w|²)/|w|², w=1−exp(ik). All clover B antisymmetric matrices have bounded support; store only triples (l,m,b). Compute (G B G^T)_{ij} by sum over this support, B G L and its convolution with G by FFT. F1 quadratic Wick terms, F1 P1 F0 and reverse, cubic curvature and W1_source S1 all evaluated directly. Gauge cubic Wilson triples sparse O(V), W1_end S1 uses P1link FFT plus scalar convolution. P1link and internal P2 use AP p,k 4×4 spin blocks, O(V²) arithmetic O(V) memory, no dense matrices. External P2 root substitution from check_overlap_np_external_P2_resolvent_dec26.py is O(N_quad V logV), full Q order2 transformed resolvent, no dense spin.
 
Connected W0 normalization via same-color Gaussian second derivatives. Wilson quartic Hessian translational local stencil from quartic ordered slots and Γ of remaining pair; generate at origin only and apply all shifts to UX=G LX, UY=G LY. Haar direct. FP ghost Hess: free G0 on nonconstant scalar sites, Q1(u)=−1/2 Σ d_l^T u_l s_l (d_l=e_x−e_y,s_l=e_x+e_y), mixed Q2(u,v)=1/6 Σ d_l^T u_l v_l d_l. Tr(G0Q2)=Σ u_l v_l [2G0(0)−2G0(eμ)]/6. Tr(G0Q1u G0Q1v)=1/4Σ_{lm}u_l v_m(s_l^T G0 d_m)(s_m^T G0 d_l). Translation invariant 16 kernels evaluated by FFT; multiply mixed coefficient −2 colour trace. 
 
S1²: directional derivative d_u S1 = ε_{0bc} Σ B_u[l,m] A_l^b A_m^c, sparse local antisymmetric B_u from Wilson cubic triples. Group pairs by type (μ,ν,Δ), anchor x: B_u[(x,μ),(x+Δ,ν)] = b_u^{type}(x). Then Wick contraction 4Σ_{lmrs} B_u[l,m]B_v[r,s] G_{lr}G_{ms} becomes finite type-pair convolution kernel G_{μρ}(x−y) G_{νσ}(x−y+Δ−δ). Type count63 in test, O(T² V logV) and O(T V) memory. No full dense B_u or G.
 
Pf Hessian: mixed derivative of log Pf = −Tr(Q S2−Q S_u Q S_v) after same-color adjoint trace −2 and Pf factor1/2; Q_p=U_p† I_p Γ5 U_p/2. Only diagonal momentum loop in S2. Form eigenbasis vertices h_u(p+k,p), reverse from h_v(p,p+k) along −k; use explicit external amplitudes without conjugation (directions may be complex); spin reverse vertex −forward†. Same/opposite-gap S2 solved by summed p,k ordered products, H2 diagonal from mean(uμ vμ). Reduce 36 source directions to rank≤4 via SVD of M_pq=K_p P0 J_q (bilinear, not Hermitian quadratic). O(V²), O(V) memory.
 
Small 2³×4 y2 fully validated: C2 −.005428997938123064 +1.36e−18i vs dense −.005428997938123058. External P2 −.00007843632848199926, internal P2 −.0023824298776452214, FP −.0003994002023273136, Pf +.0000594322983270314, S1² +.0003822678856290281, Wilson +.002547790533167195, Haar −.0008808563700819, all reproduce previous data. Numerical quadrature not interval certified.
 
## Complete code
Default shape 4⁴, set SEP=2 QUAD=128 OPENBLAS_NUM_THREADS=2. For 6⁴ change shape=(6,6,6,6).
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
def momentumP1link():
 coords=np.array(sites);dims=np.array(shape);kp=2*np.pi*coords/dims;ap=kp+np.pi/dims
 hp=np.array([ch4@((3-np.sum(np.cos(p0)))*e4+1j*sum(np.sin(p0[m])*G[m]for m in range(4)))for p0 in ap])
 evp,Up=np.linalg.eigh(hp);sp=np.sign(evp);Dp=(e4+ch4@(Up*sp[:,None,:])@Up.conj().transpose(0,2,1))/2;Ip=np.linalg.inv(Dp)
 coeff=np.zeros((V,4,4,4),complex)
 for ik,k in enumerate(kp):
  shift=np.ravel_multi_index(((coords+coords[ik])%dims).T,shape)
  gap=evp[shift,:,None]-evp[:,None,:];sd=sp[shift,:,None]-sp[:,None,:];off=sd!=0;divk=np.zeros_like(gap);divk[off]=sd[off]/gap[off]
  for m in range(4):
   h=ch4@((G[m]-e4)[None,:,:]*np.exp(1j*ap[:,m])[:,None,None]+(G[m]+e4)[None,:,:]*np.exp(-1j*(ap[:,m]+k[m]))[:,None,None])/2
   he=Up[shift].conj().transpose(0,2,1)@h@Up
   dp=ch4@Up[shift]@(divk*he)@Up.conj().transpose(0,2,1)/2
   pp=Ip[shift]@dp@Ip@Ci
   phase=np.exp(1j*(ap+k)@np.array(x)-1j*ap@np.array(y))/V**2
   coeff[ik,m]=np.einsum('p,pij->ij',phase,pp)
 return np.fft.fftn(coeff.reshape(*shape,4,4,4),axes=(0,1,2,3)).reshape(4*V,4,4)
P1link=momentumP1link()

cx=UX.T@K0;cy=UY.T@J0
pc=np.stack([gaugev(P1link[:,i,j])for i in range(4)for j in range(4)],axis=1).reshape(4*V,4,4)
EWS=0j
perms=list(itertools.permutations(range(3)))
for u0 in sites:
 for m,n in planes:
  used=[];u=u0
  for mu,sgn in leaves(m,n)[0]:
   v=nb(u,mu,sgn);used.append((4*ix[u if sgn==1 else v]+mu,sgn));u=v
  for i,j,k in itertools.combinations(range(4),3):
   ls=[used[i][0],used[j][0],used[k][0]];weight=-.5*used[i][1]*used[j][1]*used[k][1]
   for pi in perms:
    sign=(-1)**((pi[0]>pi[1])+(pi[0]>pi[2])+(pi[1]>pi[2]))
    EWS+=6*weight*sign*(cx[ls[pi[0]]]@pc[ls[pi[2]]]@cy[ls[pi[1]]])
print("Exact E W1 S1 (end part)",EWS,"contribution",-EWS)


cross10=0j;cross01=0j
for i in range(6):
 for j in range(6):
  wt=Bapply(Bx[i],UY[j]);cross10+=-12*np.einsum('n,a,nab,b->',wt,K0[i],P1link,J0[j])
  wt=-Bapply(By[j],UX[i]);cross01+=-12*np.einsum('n,a,nab,b->',wt,K0[i],P1link,J0[j])
print("F1P1F0,F0P1F1",cross10,cross01,flush=True)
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

cross02=0j
for i,u0 in enumerate(UX):
 u=u0.reshape(*shape,4)
 if np.linalg.norm(u)<1e-13 or np.linalg.norm(K0[i])<1e-13:continue
 p1u=inv(D1(u,right))
 for j,v0 in enumerate(UY):
  v=v0.reshape(*shape,4)
  if np.linalg.norm(v)<1e-13 or np.linalg.norm(J0[j])<1e-13:continue
  P2=inv(ch4@S2(u,v,right)/2-D1(v,p1u))[x]
  cross02+=6*K0[i]@P2@J0[j]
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

## 4⁴ y2 independent sparse regression
Tree .012826427388780686, total C2 −.005324667413960986 (imag −1.42e−18), dense previous −.005324667413960973. Independent root external P2 FFT −2.2481539935789486e−05 agrees integrated external −2.2481539935789483e−05. Norm Wilson +.0018833920278893707, Haar −.0000851136385366627, FP −.00005125890530137319, S1² +.00016167625447281516 (72 pair types), Pf +.00014358134590310032. All terms and full result reproduce. Bounded local-stencil Wilson optimization also validated on this geometry.

## 6⁴ y2 full benchmark, 1296 sites
Completed before 19:42:28 UTC checkpoint, same standalone code with shape=(6,6,6,6), SEP=2, QUAD=128 and two BLAS threads. No dense covariance or spin matrices. Tree +.0036226237502305 (imag −2.39e−18), total effective-beta C2 **−.0015019581526799185 +1.10110e−18 i**, bare-beta collar slope −.00181131187511525 κ. Rescaled r⁷ C2 -0.19225064354302956, ratio C2/tree -0.4146050642395176. Componentwise: F1P0F1 −.00023245179388484293; F1P1F0 +.0003970513003019053, reverse +.0004086704634403626; external P2 −.000041293012787793745 (matches root's independent FFT run exactly real part; imag −1.22e−20); F2P0F0 and reverse −.0005941963624713645 and −.0005941963624713647; internal P2 −.0011929752801924526; −W1 end S1 −.00037668755240565367, −W1 source S1 +.00015588091174716144. Normalization Wilson +.00047552571192716633, Haar +.00007032322192723645, FP +.00004934866122286318, S1² −.00007199367884599768 (72 finite pair types), Pf +.00004503561981285599. The C2 result differs from 4³×6 y2 (−.0014392395487486784) by about4.36%, but much larger difference vs 4⁴ y2 (−.005324667413960973); temporal period still dominates this finite comparison. No actual continuum or renormalized physical KJ interpretation established. Numerical deterministic quadrature and Wick floating-point sums, not interval certification or full toron integration.
