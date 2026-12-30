# Scalable general deterministic K–bareS Wick benchmark
Research-only. The full formula and meaning of each Wick term are in np-literal-overlap-KJ-general-Wick-dec27.md. This is same literal overlap, bare clover K and bare S, toron-projected transverse Gaussian. AP spin, periodic gauge, effective β convention (bare β correction −κ EW0/2 separately). No identification with renormalized physical current, no NP theorem.
 
## Scaling
Free Gaussian gauge covariance via FFT: G(k)=(I−ww†/|w|²)/|w|² for k≠0, zero k=0. Transform to site differences. P1link and internal P2 use earlier O(V²) AP momentum loop; no color dense matrices. For external P2 use the momentum eigensystem with precomputed forward and backward vertex blocks E_{p,q,μ}. A general direction h has Fourier coefficient A(p−q), so H1/H2 eig matrices assemble in O(V²). Q_p=U_p† I_p Γ5 U_p/2, local left L=I Γ5 U/2 with Fourier x-phase, right R=U† I Ci with Fourier y-phase. Ordered P2=L S2 R−L S_v Q S_u R; S2 same/opposite gaps require three dense spin-only multiplications O(V³), but 36 source pairs fixed. For Pf Hessian only momentum-diagonal S2 is needed in trace Tr(Q S2), products on diagonal direct indexed contractions O(V²), no full S2. Gauge gradS1 cov products precomputed for each six source directions. Dense spin matrix O(V²) memory only; no 12V × 12V color eigenproblem. 
Small 2³×4 separation2 streamlined implementation reproduces −.0054289979381230615 (dense −.005428997938123058). Final vectorized implementation small separation1 reproduces −.008609094381741891 (dense −.008609094381741882), all previously canceled terms <1.4e−18. Therefore same finite scheme, no approximation from momentum acceleration.
 
## Reproducible complete code (default 4⁴)
Set SEP=1 or 2; shape variable can be changed. Run OPENBLAS_NUM_THREADS=2.
```python
import numpy as np,itertools,math
from scipy.linalg import expm
shape=(4,4,4,4)
sites=list(itertools.product(*(range(n) for n in shape))); ix={x:i for i,x in enumerate(sites)}; V=len(sites)
p=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));e3=np.eye(3);e4=np.eye(4)
G=[np.block([[z,-1j*s],[1j*s,z]])for s in p]+[np.block([[z,e2],[e2,z]])];eps=np.array([[0,1],[-1,0]]);Ci=np.block([[eps,z],[z,-eps]])
planes=list(itertools.combinations(range(4),2))
def nb(x,m,d=1):y=list(x);y[m]=(y[m]+d)%shape[m];return tuple(y)
d=np.zeros((4*V,V));curl=np.zeros((6*V,4*V))
for x in sites:
 for m in range(4):
  l=4*ix[x]+m;d[l,ix[x]]+=1;d[l,ix[nb(x,m)]]-=1
 for k,(m,n) in enumerate(planes):
  l=6*ix[x]+k;curl[l,4*ix[x]+m]+=1;curl[l,4*ix[nb(x,m)]+n]+=1;curl[l,4*ix[nb(x,n)]+m]-=1;curl[l,4*ix[x]+n]-=1

import os, time
ch4=np.diag([1,1,-1,-1]); coords=np.array(sites);dims=np.array(shape);kp=2*np.pi*coords/dims;ap=kp+np.pi/dims
gmode=np.zeros((V,4,4),complex)
for i,k in enumerate(kp):
 w=1-np.exp(1j*k);lam=np.vdot(w,w).real
 if lam<1e-10:continue
 gmode[i]=(e4-np.outer(w,w.conj())/lam)/lam
gsite=np.fft.ifftn(gmode.reshape(*shape,4,4),axes=(0,1,2,3)).reshape(V,4,4)
index=np.ravel_multi_index(((coords[:,None,:]-coords[None,:,:])%dims).transpose(2,0,1),shape)
cov=gsite[index].transpose(0,2,1,3).reshape(4*V,4*V)
assert np.max(abs(cov.imag))<1e-12
cov=cov.real
assert np.max(abs(d.T@cov))<1e-10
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
LX=linearclover(x);LY=linearclover(y);mean=3*np.sum(M*(LX@cov@LY.T));print("SHAPE",shape,"sep",y[-1],"tree",mean,"collar",-.5*mean,flush=True)
def Bmat(x0,m,n):
 Bm=np.zeros((4*V,4*V))
 for path in leaves(m,n):
  used=[];u=x0
  for mu,sgn in path:
   v=nb(u,mu,sgn);used.append((4*ix[u if sgn==1 else v]+mu,sgn));u=v
  for i in range(len(used)):
   for j in range(i+1,len(used)):
    l,sl=used[i];r,sr=used[j];Bm[l,r]+=sl*sr/16;Bm[r,l]-=sl*sr/16
 return Bm
levi=np.zeros((3,3,3))
for a,b,c0 in itertools.permutations(range(3)):
 levi[a,b,c0]=(-1)**((a>b)+(a>c0)+(b>c0))
Bx=[Bmat(x,m,n)for m,n in planes];By=[Bmat(y,m,n)for m,n in planes]

C11=np.array([[4*np.sum(h*(cov@j@cov.T))for j in By]for h in Bx]);c11=3*np.sum(C11*M)
print("F1P0F1",c11,flush=True)

def momentumP1link():
 coords=np.array(sites);dims=np.array(shape);kp=2*np.pi*coords/dims;ap=kp+np.pi/dims
 hp=np.array([ch4@((3-np.sum(np.cos(p0)))*e4+1j*sum(np.sin(p0[m])*G[m]for m in range(4)))for p0 in ap])
 evp,Up=np.linalg.eigh(hp);sp=np.sign(evp);Dp=(e4+ch4@(Up*sp[:,None,:])@Up.conj().transpose(0,2,1))/2;Ip=np.linalg.inv(Dp)
 coeff=np.zeros((V,4,4,4),complex)
 for ik,k in enumerate(kp):
  shift=np.array([ix[tuple((coords[p0]+coords[ik])%dims)]for p0 in range(V)])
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
cx=(linearclover(x)@cov).T@K0;cy=(linearclover(y)@cov).T@J0
pc=np.einsum('lk,lab->kab',cov,P1link)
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

LX=linearclover(x);LY=linearclover(y)
cross10=0j;cross01=0j
for p0 in range(6):
 Mx=cov@Bx[p0]@cov
 for q0 in range(6):
  wt=Mx@LY[q0]
  for n in range(4*V):cross10+=-12*wt[n]*(K0[p0]@P1link[n]@J0[q0])
for q0 in range(6):
 My=cov@By[q0]@cov
 for p0 in range(6):
  wt=LX[p0]@My
  for n in range(4*V):cross01+=-12*wt[n]*(K0[p0]@P1link[n]@J0[q0])
print("Exact F1 P1 F0",cross10,"F0 P1 F1",cross01)

# External P2 in AP momentum eigenbasis, dense only on spin, no colour matrices.
ss=sp.reshape(-1);ee=evp.reshape(-1);diff=ee[:,None]-ee[None,:];ds=ss[:,None]-ss[None,:];opp=ds!=0
div=np.zeros_like(diff);div[opp]=ds[opp]/diff[opp]
diagden=ss[:,None]+ss[None,:]
Q=Up.conj().transpose(0,2,1)@Ip@ch4@Up/2
left=(np.exp(1j*ap@np.array(x))[:,None,None]/np.sqrt(V)* (Ip@ch4@Up/2)).transpose(1,0,2).reshape(4,4*V)
right=(np.exp(-1j*ap@np.array(y))[:,None,None]/np.sqrt(V)*(Up.conj().transpose(0,2,1)@Ip@Ci)).reshape(4*V,4)
def applyQ(A):
 return (Q@A.reshape(V,4,-1)).reshape(4*V,-1)
# Momentum vertex is a sum of four forward/backward rank-local blocks.
afindex=index
EVf=[];EVb=[]
for m in range(4):
 l=Up.conj().transpose(0,2,1)@ch4@(G[m]-e4)/2
 f=np.einsum('pab,qbc->paqc',l,Up,optimize=True)*np.exp(1j*ap[:,m])[None,None,:,None]
 l=Up.conj().transpose(0,2,1)@ch4@(G[m]+e4)/2
 b=np.einsum('pab,qbc->paqc',l,Up,optimize=True)*np.exp(-1j*ap[:,m])[:,None,None,None]
 EVf.append(f);EVb.append(b)
def heig(a,odd):
 af=np.fft.fftn(a.reshape(*shape,4),axes=(0,1,2,3)).reshape(V,4)/V
 H=np.zeros((V,4,V,4),complex)
 for m in range(4):H+=(EVf[m]+(1 if odd else -1)*EVb[m])*af[afindex,m][:,None,:,None]
 return H.reshape(4*V,4*V)
def p2ordered(u,v):
 hu=heig(u,True);hv=heig(v,True);h2=heig(u*v/2,False)
 su=div*hu;sv=div*hv
 s2=np.zeros_like(hu);s2[~opp]=-(sv@su)[~opp]/diagden[~opp]
 s2[opp]=(ds*h2-(hv@su-sv@hu))[opp]/diff[opp]
 return left@s2@right-left@sv@applyQ(su@right)
cross02=0j
for i in range(6):
 u=cov@LX[i]
 if np.linalg.norm(u)<1e-12 or np.linalg.norm(K0[i])<1e-12:continue
 for j in range(6):
  v=cov@LY[j]
  if np.linalg.norm(v)<1e-12 or np.linalg.norm(J0[j])<1e-12:continue
  cross02+=6*K0[i]@p2ordered(u,v)@J0[j]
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
    val+=fac*c3slot[i]*v[ls[i]]*cov[ls[j],ls[k2]]
 return val
c20=3*sum(M[i,j]*f2read(x,cov@LY[j],i)for i in range(6)for j in range(6))
c02source=3*sum(M[i,j]*f2read(y,cov@LX[i],j)for i in range(6)for j in range(6))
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
  shift=np.array([ix[tuple((coords[p0]+coords[ik])%dims)]for p0 in range(V)])
  for b in range(4):
   if le[b]<1e-10:continue
   a=ve[:,b]*np.sqrt(le[b]/V)
   # H_u from p -> p+k. H_v from p+k -> p; Hermitian for real A, conjugate modes
   h=np.array([sum(a[m]*ch4@((G[m]-e4)*np.exp(1j*ap[p0,m])+(G[m]+e4)*np.exp(-1j*(ap[p0,m]+k[m])))/2 for m in range(4)) for p0 in range(V)])
   he=Up[shift].conj().transpose(0,2,1)@h@Up
   hve=-he.conj().transpose(0,2,1)
   gap=evp[shift,:,None]-evp[:,None,:];sd=sp[shift,:,None]-sp[:,None,:];off=sd!=0
   su=np.zeros_like(he);su[off]=sd[off]*he[off]/gap[off];sv=-su.conj().transpose(0,2,1)
   h2=np.array([sum((abs(a[m])**2/2)*ch4@((G[m]-e4)*np.exp(1j*ap[p0,m])+(-G[m]-e4)*np.exp(-1j*ap[p0,m]))/2 for m in range(4)) for p0 in range(V)])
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
p2avg=momentumInternal();internal=3*np.sum((LX@cov@LY.T)*(K0@p2avg@J0.T));print("internal P2",internal,flush=True)
# all-cross source-only cubic Wilson
triples=[]
for u0 in sites:
 for m,n in planes:
  ls=pathlinks(u0,leaves(m,n)[0])
  for ids in itertools.combinations(range(4),3):
   triples.append(([ls[i][0] for i in ids],-.5*math.prod(ls[i][1] for i in ids)))
BGX=[cov@b@cov for b in Bx];BGY=[cov@b@cov for b in By]
LXcov=LX@cov;LYcov=LY@cov
Wsource=0j
for ls,wt in triples:
 for perm in perms:
  i,j,k=[ls[t]for t in perm];sgn=levi[perm]
  # F1 at x: eps(b,c,a) with color slots b,c,a; F1 at y: a,b,c (cyclic)
  Wsource+=6*wt*sgn*(np.array([b[i,j]for b in BGX])@M@LYcov[:,k] + LXcov[:,k]@M@np.array([b[i,j]for b in BGY]))
print("W1 source S1",Wsource)
# W0 covariance for Gaussian variables of fixed color: 3 * sum M_pq E[d_u d_v Y]
# S2 Wilson Hessian color trace constants with external two fixed color0.
slots4=[]
for i,j in itertools.permutations(range(4),2):
 ct=0.
 for b in range(3):
  cs=[b]*4;cs[i]=cs[j]=0;ct+=-2*np.trace(tprod(cs)).real
 slots4.append((i,j,[k for k in range(4)if k not in (i,j)],ct))
HW=np.zeros((4*V,4*V))
for u0 in sites:
 for m,n in planes:
  for ls,fac in monomials(pathlinks(u0,leaves(m,n)[0]),4):
   for i,j,(k,l),ct in slots4:
    HW[ls[i],ls[j]]+=fac*ct*cov[ls[k],ls[l]]
# S1 derivative sparse antisymmetric matrix
def gradS1(u):
 h=np.zeros_like(cov)
 for ls,wt in triples:
  for i in range(3):
   j,k=(i+1)%3,(i+2)%3
   w=wt*u[ls[i]]/2;h[ls[j],ls[k]]+=w;h[ls[k],ls[j]]-=w
 return h
# FP spin/color stripped scalar, same-color generator trace -2
qi0=np.linalg.pinv(d.T@d)
def fpops(u,v):
 # directional quadratic mixed: Q2(u+v)-Q2(u)-Q2(v), no 1/2
 q1=np.zeros((V,V));q2=q1.copy();q1v=q1.copy()
 for x0 in sites:
  for m in range(4):
   l=4*ix[x0]+m;i=ix[x0];j=ix[nb(x0,m)]
   for a,sgn in [(i,1),(j,-1)]:
    for b in (i,j):
     q1[a,b]+=-sgn*u[l]/2;q1v[a,b]+=-sgn*v[l]/2
    for b,sgb in [(i,1),(j,-1)]:q2[a,b]+=sgn*sgb*u[l]*v[l]/6
 return -2*np.trace(qi0@q2-qi0@q1@qi0@q1v)

# Pf Hessian from ordered Q blocks and diagonal momentum trace. Same-colour trace factor −2.
def pfhess(u,v):
 hu=heig(u,True);hv=heig(v,True);h2=heig(u*v,False)
 su=div*hu;sv=div*hv
 # Only s2 momentum diagonal contributes to Tr(Q s2).
 HU=hu.reshape(V,4,V,4);HV=hv.reshape(V,4,V,4);SU=su.reshape(V,4,V,4);SV=sv.reshape(V,4,V,4)
 prod=np.einsum('paqb,qbpc->pac',SV,SU,optimize=True)+np.einsum('paqb,qbpc->pac',SU,SV,optimize=True)
 comm=np.einsum('paqb,qbpc->pac',HV,SU,optimize=True)+np.einsum('paqb,qbpc->pac',HU,SV,optimize=True)-np.einsum('paqb,qbpc->pac',SV,HU,optimize=True)-np.einsum('paqb,qbpc->pac',SU,HV,optimize=True)
 gap=evp[:,:,None]-evp[:,None,:];sd=sp[:,:,None]-sp[:,None,:];op=sd!=0;den=sp[:,:,None]+sp[:,None,:]
 hdiag=h2.reshape(V,4,V,4)[np.arange(V),:,np.arange(V),:]
 s2=np.zeros_like(hdiag);s2[~op]=-prod[~op]/den[~op];s2[op]=(sd*hdiag-comm)[op]/gap[op]
 term1=np.einsum('pab,pba->',Q,s2)
 qu=applyQ(su).reshape(V,4,V,4);qv=applyQ(sv).reshape(V,4,V,4)
 term2=np.einsum('paqb,qbpa->',qu,qv)
 return -(term1-term2)
GBv=[cov@gradS1(cov@LY[j])@cov.T for j in range(6)]
out=np.zeros(5,complex)
for i in range(6):
 u=cov@LX[i];Bu=gradS1(u)
 if np.linalg.norm(u)<1e-12:continue
 for j in range(6):
  v=cov@LY[j];Bv=gradS1(v);
  if abs(M[i,j])<1e-14:continue
  if np.linalg.norm(v)<1e-12:continue
  # Wilson + Haar - log FP - log Pf ; last entry +1/2 Hess S1^2 (d_uv S1=0)
  out+=3*M[i,j]*np.array([-u@HW@v,-u@v/6,fpops(u,v),pfhess(u,v),4*np.sum(Bu*GBv[j])])
print("normalization Wilson,Haar,FP,Pf,S1^2",out)
total=c11+cross10+cross01+cross02+internal+c20+c02source-EWS-Wsource+sum(out)
print("GENERAL TOTAL effective-beta",total,"bare beta symbolic collar slope",-mean/2)

```

## Isotropic 4⁴ results
Separation 2: tree .012826427388780651, C2 effective beta −.005324667413960973 (imag −1.33e−18), bare collar slope −.006413213694390326 κ. Terms F1P0F1 −.0006640189405657324, F1P1F0 and reverse +.0004183389803049049, external P2 −.000022481539935789442, F2P0F0 and reverse −.0020471931352045334, internal P2 −.0035590776715902863, −W1 end S1 −.00031502012150788633, −W1 source S1 +.00044136208501073553, normalization Wilson +.00188339203, Haar −.0000851136385, FP −.0000512589053, Pf +.000143581346, S1² +.000161676254. Ratio C2/tree −.41513254256742527, r⁷ C2 −.6815574289870046.
Separation 1: tree −.046596038990994265, C2 +.0025978490630716618 (imag 7.61e−19), collar slope +.023298019495497133 κ. F1P0F1 −.0002537319839389986, F1P1F0 −.004017861112585859, reverse −.0037402864808012393, external P2 −.00036169129849858265, F2P0F0 and reverse +.007437074117265532, internal P2 +.006296954767412036, −W1 end S1 −.001680087860561655, −W1 source S1 −.00023429353644995098, normalized Wilson −.00857554, Haar +.00246786, FP +.0015536, Pf −.00055599, S1² −.00317523. Ratio C2/tree approximately −.05575, r⁷ C2 +.0025978490630716618. Bare source tree substantial and r⁷ C2 changes sign between r=1 and2. This is a direct demonstration that these rough finite-lattice numbers cannot by themselves determine a physical continuum correction; fitting/restoring the Ward current and controlling separation/volume are essential.

## 4³×6, separation 2 (final vectorized code)
Tree +.0037265963838353255, C2 effective beta **−.0014392395487486784** (imag +5.09567e−19), bare beta collar slope −.0018632981919176627 κ. F1P0F1 −.0001794695726569399, F1P1F0 +.0003452032974110044, reverse +.000356951969130672, external P2 −.00004580068536610266, F2P0F0 and reverse −.0005918252788795136, internal P2 −.0010913664563804285, −W1 end S1 −.0003303729548919364, −W1 source S1 +.00009989019934023636, normalization Wilson +.000586065637, Haar −.0000766920725, FP −.0000456587058, Pf +.0000367084025, S1² +.0000889519510. Ratio C2/tree -0.38620752035063344; r⁷ C2 -0.18422266223983083. Compared with 4⁴ at same separation (−.005324667413960973), finite-period effect remains large even when spatial size is 4. The code has no statistical errors, but ordinary floating-point roundoff, finite regulators, toron projection, and bare source matching remain. No conclusion about continuum coefficient sign beyond these specified finite schemes.
