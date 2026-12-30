# Deterministic finite Wick evaluation of the literal overlap K–bareS coefficient

Research-only, December 26. Follow-up to np-literal-overlap-KJ-finite-Taylor-dec27.md and np-literal-overlap-KJ-gaussian-batch-dec27.md. Exact finite Gaussian/Wick contractions evaluated by double precision matrix arithmetic; no MC in the result below, not rigorous interval arithmetic, not the interacting gauge integral, continuum Ward current or coefficient, no grade. Code uses the pinned donor gamma/charge convention: bigC=C^{-1}=diag(ε,−ε) on spin (site/color identities), P=−(D^{-1}−I)C^{-1} in original field order. Actual overlap sign and clover are those of the earlier regression. AP spin, periodic gauge, shape 2×2×2×4, source sites x=0,y=e4, highest K+++ and bare S_{−dot−−}; Gaussian transverse lattice gauge fields, remove gradients AND harmonic torons. This is a special tiny anisotropic, harmonic-constrained perturbative prescription, not equivalent to the full toron gauge integration.

## 1. Exact normalization and source-term cancellations on this geometry

Let F(g)/g=F0+g F1+g² F2, P(g)=P0+g P1+g² P2, W(g)=K(F/g) P(g) S(F/g)^T. Let action expanded as S0+g S1+g² S2 with Wilson, local harmonic-fixed FP, Haar, log Pf and donor collar if in bare-β units. The normalized coefficient is
 C2=E W2−E W1 S1−Cov(W0,S2)+½Cov(W0,S1²)
since E S1=0 by color/parity. All Wick covariances under transverse Gaussian.

Linear clover lattice Fourier multiplier (up to fixed donor sign) is ¼(1+e^{-ip_mu})(1+e^{-ip_nu})[(1−e^{ip_nu})A_mu−(1−e^{ip_mu})A_nu]. For spatial axes of length2, p_i=0 or π. Thus purely spatial F0 vanish; F0_i4 only with p_i=0,p4=±π/2 (sin p4 factor). At x,y same spatial point and odd temporal separation, any two-point linear-clover covariance with an inserted translation-invariant, time/spatial-reflection-even scalar Y is zero: for unequal spatial i,j a spatial reflection flips one factor only; for equal i the time reflection makes the momentum coefficient even, the two ±π/2 phases cancel. The same argument applies with one F0 and one higher clover F_m (m=1,2) of the same two-form transformation type; translation invariance forces the other momentum opposite the F0 support, diagonal component even, off-components zero by spatial reflections (spatial-spatial components versus temporal-spatial can choose reflection of a spatial index or time; if the spatial-spatial pair shares i, reflect its other axis; otherwise reflect i). Thus:
- E W0=0 exactly.
- E(W0 Y)=0 for Y=S2,S1², including all logPf, FP, Haar and actual collar scalar terms; no covariance normalizer contribution in THIS geometry.
- E(F0 P0 F2)=E(F2 P0 F0)=0, and pure source-only pieces of E(W1 S1) with P0 and one F1 also vanish. P0 is the fixed deterministic spin-color kernel, so the curvature covariance argument is componentwise before contracting external spin.
This does not assert vanishing on arbitrary finite geometries.

The actual donor collar quadratic from β_N=β_bare+2κ would enter S2 as κ S0/2 for g²=4/β_bare; in effective beta convention absorbed. Its connected contribution is exactly −κ/2 Cov(W0,S0)=−κ/2 E W0=0 by the above (also Gaussian Euler degree2). It is therefore unnecessary to know κ numerically for **this specific coefficient**. No claim the whole regulator is reproduced.

## 2. Deterministic Wick contractions

Use real gauge link indices l=(x,μ), covariance Γ=(curlᵀcurl)^+ on positive eigenvalues only, each color independent. Let linear clover F0^a(x)_p = L_x[p,l] A_l^a. Antisymmetric B_{x,p}[l,m] sums ±1/16 over ordered pairs of signed edge locations in each clover leaf, in the order used by the donor; expansion of antihermitian link logs gives exactly
 F1^a(x)_p = Σ_lm,bc B_{x,p}[l,m] ε_{bc a} A_l^b A_m^c.
The phase follows t_a=iσ_a/2, [t_b,t_c]=−ε_{bc a} t_a and donor iTrσ against U−U†. Thus E F1_x^a F1_y^b=4 δ_ab Σ B_x[l,m](Γ B_y Γ^T)[l,m]. No Gaussian sample.

P1 linear in gauge A: strip identity color H0,D0,P0 to spin/site matrices. The link derivative H1_l multiplies ad(t_c)_{ab}=ε_{abc}. For forward link its spin row is chir(γ_mu−1)/2 and backward chir(γ_mu+1)/2, with AP sign. Compute P1_link[l]_{xy} by free spin eigendecomposition and opposite-sign divided difference; no color dimension needed. Then E F1_x P1 F0_y has color factor −12 Σ B_x[l,m] Γ_{ln}Γ_{mk} L_y[q,k] P1_link[n], with K_p,J_q spin row contractions. For the reversed mark use −12 L_x[p,k] Γ_{kl}B_y[l,m]Γ_{mn} P1_link[n]. The two Wick cross pairings give ±6; antisymmetric B adds them with the same − sign. Internal color tadpoles vanish.

For F0 P2 F0, internal F0 cross covariance zero by §1. P2 spin coefficient carrying ordered color generators ad^c ad^d: external color contractions with x index a and y index b give one zero (c=a,d=b since ad^a_{ak}=0), and one +6 (c=b,d=a summed unequal a,b; ad^b ad^a has ab entry +1). Thus for each curvature pair choose u=Γ L_x[p]^T,v=Γ L_y[q]^T, evaluate ordered spin coefficient of H(v) then H(u). The H2 derivative ordered product of ad^b ad^a has spin H_even(u*v/2) because same-link Wilson link exponential has coefficient 1/2 and its transpose reverses order. In H0 eigenbasis let h_u,h_v,h2 be those spin coefficients and s_u,s_v the first sign derivatives. The ordered S2 same-sign block is −(s_v s_u)/(s_i+s_j); opposite block [(s_i−s_j)h2−(h_v s_u−s_v h_u)]/(e_i−e_j). Then D2 and P2 ordered coefficient from ½ chir S2 and (D0^-1 D2 D0^-1−D0^-1 D1_v D0^-1 D1_u D0^-1) C^-1. Multiply by 6 and contract K_p,J_q. No 279^4 tensor; at most 9 nonzero u,v pairs on this geometry. Independent check against full 384-dim mixed A=u color0 + v color1 gives the same ab block numerically.

Wilson cubic S1 is sparse: for each oriented plaquette path and ordered positions i<j<k, coefficient −½ s_i s_j s_k ε_{abc} A_{l_i}^a A_{l_j}^b A_{l_k}^c. Repeated-position powers trace zero and repeated same-link color contractions vanish. All Pf and FP first traces zero by color; Haar starts at g². Thus remaining W1_end S1 Wick contraction uses only all-cross pairings (internal color tadpoles vanish). Precontract L_x Γ with K, L_y Γ with J, and P1_link Γ; for each sparse triple sum six permutations with factor 6 sgnπ times its signed Wilson coefficient. Code independently validates sparse cubic directional coefficient.

## 3. Deterministic output (double precision)

E W0 = −2.33e−18+3.08e−18i (analytically zero as above); exact per-draw W0 real and imag SD each .0226926743. This explains why the 16-seed batch had noisy covariance normalization terms.
- E(F1 P0 F1) = −.0016189165627360977
- E(F1 P1 F0) = −.0031214335303845786
- E(F0 P1 F1) = −.0028620543242165934
- E(F0 P2 F0) = −.00025936475083320214
- −E(W1 S1) = −.0007473252135714202
- all other terms analytically zero by §1.
TOTAL finite formal C2=−.008609094381741893−6.04e−19i. No confidence interval needed for these deterministic sums; numerical roundoff rather than sampling error. This finite bare tensor is not the physical continuum κ and no comparison to the continuum benchmark is claimed. It is a nonzero coefficient in this precisely defined harmonic-fixed Gaussian perturbation problem, not evidence of a genuine nonperturbative correction.

Independent directional checks: reconstructed W0 3.15e−17; F1 polynomial tensor 1.39e−16; F1F1 directional 2.61e−17; P1 sparse spin-color block 1.11e−16; W1_end directional 1.14e−17; Wilson cubic sparse expression 5e−16; P2 ordered-color block 5.06e−20. The result is independent of sampled seed in the deterministic part; seed845 only for these regressions. Future extension to larger geometries must restore the scalar normalizer and formerly canceled source terms; do not generalize the odd-time cancellation to arbitrary cutoff or moving scale.

## Reproducible code executed from stdin
```python
import numpy as np,itertools,math
from scipy.linalg import expm
shape=(2,2,2,4)
sites=list(itertools.product(*(range(n) for n in shape))); ix={x:i for i,x in enumerate(sites)}; V=len(sites); N=12*V
p=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));e3=np.eye(3);e4=np.eye(4);eN=np.eye(N)
G=[np.block([[z,-1j*s],[1j*s,z]])for s in p]+[np.block([[z,e2],[e2,z]])];eps=np.array([[0,1],[-1,0]]);Ci=np.block([[eps,z],[z,-eps]])
bigC=np.kron(np.eye(V),np.kron(Ci,e3));bigCh=np.kron(np.eye(V),np.kron(np.diag([1,1,-1,-1]),e3));planes=list(itertools.combinations(range(4),2))
def nb(x,m,d=1):y=list(x);y[m]=(y[m]+d)%shape[m];return tuple(y)
d=np.zeros((4*V,V));curl=np.zeros((6*V,4*V))
for x in sites:
 for m in range(4):
  l=4*ix[x]+m;d[l,ix[x]]+=1;d[l,ix[nb(x,m)]]-=1
 for k,(m,n) in enumerate(planes):
  l=6*ix[x]+k;curl[l,4*ix[x]+m]+=1;curl[l,4*ix[nb(x,m)]+n]+=1;curl[l,4*ix[nb(x,n)]+m]-=1;curl[l,4*ix[x]+n]-=1
ev,E=np.linalg.eigh(curl.T@curl);keep=ev>1e-9
A=(E[:,keep]/np.sqrt(ev[keep]))@np.random.default_rng(845).normal(size=(sum(keep),3));assert np.linalg.norm(d.T@A)<1e-10
T=1j*np.einsum('qa,aij->qij',A,p)/2
ad=np.array([[[np.trace(p[a]@(t@p[b]-p[b]@t)).real/2 for b in range(3)]for a in range(3)]for t in T])
def build(rots,base=False):
 h=3*eN.astype(complex) if base else np.zeros((N,N),complex)
 for x in sites:
  for m in range(4):
   i=12*ix[x];j=12*ix[nb(x,m)];sg=-1 if x[m]==shape[m]-1 else 1;R=rots[4*ix[x]+m]
   h[i:i+12,j:j+12]+=sg*np.kron((G[m]-e4)/2,R)
   h[j:j+12,i:i+12]+=sg*np.kron((-G[m]-e4)/2,R.T)
 return bigCh@h
H0=build([e3]*(4*V),True);H1=build(ad);H2=build(ad@ad/2)
e,U=np.linalg.eigh(H0);s=np.sign(e);B=U.conj().T@H1@U;C=U.conj().T@H2@U
op=s[:,None]!=s[None,:];de=e[:,None]-e[None,:];ds=s[:,None]-s[None,:]
S1=np.zeros_like(B);S1[op]=ds[op]*B[op]/de[op]
S2=np.zeros_like(B);S2[~op]=-(S1@S1)[~op]/(s[:,None]+s[None,:])[~op];S2[op]=(ds*C-(B@S1-S1@B))[op]/de[op]
D0=(eN+bigCh@U@np.diag(s)@U.conj().T)/2;D1=bigCh@U@S1@U.conj().T/2;D2=bigCh@U@S2@U.conj().T/2
I=np.linalg.inv(D0);P=[-(I-eN)@bigC,I@D1@I@bigC,(I@D2@I-I@D1@I@D1@I)@bigC]
def prod(a,b,k):return [sum((a[j]@b[t-j]for j in range(t+1)),z.copy())for t in range(k+1)]
def series(x,steps,k):
 a=[e2]+[z.copy()for _ in range(k)]
 for m,sg in steps:
  y=nb(x,m,sg);t=sg*T[4*ix[x if sg==1 else y]+m]
  a=prod(a,[np.linalg.matrix_power(t,j)/math.factorial(j)for j in range(k+1)],k);x=y
 return a
def leaves(m,n):return [[(m,1),(n,1),(m,-1),(n,-1)],[(n,1),(m,-1),(n,-1),(m,1)],[(m,-1),(n,-1),(m,1),(n,1)],[(n,-1),(m,1),(n,1),(m,-1)]]
def rows(x):
 a=np.zeros((3,24,N),complex)
 for k,(m,n) in enumerate(planes):
  q=[series(x,step,3)for step in leaves(m,n)]
  f=np.array([[sum((1j*np.trace(s@(v[j]-v[j].conj().T))/8).real for v in q)for s in p]for j in range(1,4)])
  for b in range(4):a[:,4*k+b,12*ix[x]+3*b:12*ix[x]+3*b+3]=f
 return a
K=np.zeros(24,complex);J=np.zeros(24,complex)
for k,(m,n) in enumerate(planes):
 gg=G[m]@G[n];K[4*k]=(gg@Ci)[0,0]
 J[4*k:4*k+4]=sum((G[u]@Ci)[1,3]*(gg@G[u])[1]for u in range(4))
x=(0,0,0,0);y=(0,0,0,1);R=np.einsum('i,kij->kj',K,rows(x));Trow=np.einsum('i,kij->kj',J,rows(y))
W=[sum(R[a]@P[b]@Trow[j-a-b]for a in range(j+1)for b in range(j-a+1))for j in range(3)]
sg=[0.,0.,0.]
for x0 in sites:
 for m,n in planes:
  q=series(x0,leaves(m,n)[0],4)
  for j in range(3):sg[j]+=-2*np.trace(q[j+2]).real
assert abs(sg[0]-np.sum((curl@A)**2)/2)<1e-9
pf1=.5*np.trace(I@D1);pf2=.5*np.trace(I@D2-I@D1@I@D1/2)
q0=np.kron(d.T@d,e3);q1=np.zeros((3*V,3*V));q2=q1.copy()
for x0 in sites:
 for m in range(4):
  l=4*ix[x0]+m;i=ix[x0];j=ix[nb(x0,m)];b=ad[l]
  for v,sgn in [(i,1),(j,-1)]:
   for w in (i,j):q1[3*v:3*v+3,3*w:3*w+3]+=-sgn*b/2
   for w,sgw in [(i,1),(j,-1)]:q2[3*v:3*v+3,3*w:3*w+3]+=sgn*sgw*(b@b)/12
qe,qu=np.linalg.eigh(q0);qq=qu[:,qe>1e-9];qi=np.diag(1/qe[qe>1e-9]);q1r=qq.T@q1@qq;q2r=qq.T@q2@qq
fp1=np.trace(qi@q1r);fp2=np.trace(qi@q2r-(qi@q1r@qi@q1r)/2)

# determinant-free exact Gaussian tree contraction and collar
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
LX=linearclover(x);LY=linearclover(y);Fbasis=E[:,keep]/np.sqrt(ev[keep]);X=LX@Fbasis;Y=LY@Fbasis
K0=K.reshape(6,4);J0=J.reshape(6,4)
ww=[]
for a in range(3):
 inds=[12*ix[x]+3*j+a for j in range(4)];jnds=[12*ix[y]+3*j+a for j in range(4)]
 b=P[0][np.ix_(inds,jnds)]
 H=X.T@K0@b@J0.T@Y
 ww.append((H+H.T)/2)
mean=sum(np.trace(h)for h in ww)
varR=2*sum(np.sum(h.real*h.real)for h in ww);varI=2*sum(np.sum(h.imag*h.imag)for h in ww)
print("Exact E W0",mean,"collar coefficient -EW0/2",-mean/2,"exact per-draw sd",np.sqrt(varR),np.sqrt(varI))
# verify actual random direction W0 and clover linear map on seed845
Wdirect=0
for a,h in enumerate(ww):
 xi=Fbasis.T@A[:,a]
 # inverse transform: Fbasis^+ A
 xi=(E[:,keep].T@A[:,a])*np.sqrt(ev[keep])
 Wdirect+=xi@h@xi
print("same W0 directional, matrix", W[0],Wdirect,abs(W[0]-Wdirect))

# Exact pure nonlinear clover F1*F1 contribution to W2 (other bare source terms
# F0*F2 vanish by the same temporal-reflection and Fourier support).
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
f1=np.array([np.einsum('lm,bca,lb,mc->a',h,levi,A,A)for h in Bx])
f1st=rows(x)[1,np.arange(6)*4,12*ix[x]:12*ix[x]+3]
print("F1 quadratic tensor check",np.max(abs(f1-f1st)))
cov=Fbasis@Fbasis.T
C11=np.array([[4*np.sum(h*(cov@j@cov.T))for j in By]for h in Bx])
c11=0
for a in range(3):
 inds=[12*ix[x]+3*j+a for j in range(4)];jnds=[12*ix[y]+3*j+a for j in range(4)]
 c11+=np.sum(C11*(K0@P[0][np.ix_(inds,jnds)]@J0.T))
print("exact pure F1F1 P0 contribution W2", c11)
# direct directional F1F1 matches source-only part of series computation
W11=R[1]@P[0]@Trow[1]
X11=np.array([np.einsum('lm,bca,lb,mc->a',h,levi,A,A)for h in By])
w11=0
for a in range(3):
 inds=[12*ix[x]+3*j+a for j in range(4)];jnds=[12*ix[y]+3*j+a for j in range(4)]
 w11+=f1[:,a]@K0@P[0][np.ix_(inds,jnds)]@J0.T@X11[:,a]
print("F1F1 directional check", W11,w11,abs(W11-w11))

# Exact determinant-free gauge self-interaction term E[W1 S1].
# Pure source F1*F0 parts vanish by odd time separation and symmetry; remaining F0 P1 F0.
spin0=[12*v+3*j for v in range(V)for j in range(4)]
Hs=H0[np.ix_(spin0,spin0)]
ee,UU=np.linalg.eigh(Hs);ss=np.sign(ee);dif=ee[:,None]-ee[None,:];opp=ss[:,None]!=ss[None,:]
ssdif=ss[:,None]-ss[None,:];div=np.zeros_like(dif);div[opp]=ssdif[opp]/dif[opp]
is0=I[np.ix_(spin0,spin0)];ch0=bigCh[np.ix_(spin0,spin0)];ci0=bigC[np.ix_(spin0,spin0)]
sx=slice(4*ix[x],4*ix[x]+4);sy=slice(4*ix[y],4*ix[y]+4)
left=(is0@ch0@UU)[sx,:]/2;right=(UU.conj().T@is0@ci0)[:,sy]
P1link=np.zeros((4*V,4,4),complex)
ch4=np.diag([1,1,-1,-1])
for u in sites:
 for m in range(4):
  i=ix[u];j=ix[nb(u,m)];sgn=-1 if u[m]==shape[m]-1 else 1
  Ui=UU[4*i:4*i+4];Uj=UU[4*j:4*j+4]
  heig=sgn*(Ui.conj().T@ch4@(G[m]-e4)@Uj + Uj.conj().T@ch4@(G[m]+e4)@Ui)/2
  P1link[4*i+m]=left@(div*heig)@right
# Check actual color blocks at x,y against full P1 directional
P1full=P[1][12*ix[x]:12*ix[x]+12,12*ix[y]:12*ix[y]+12].reshape(4,3,4,3)
P1pred=np.einsum('lc,lab,ijc->aibj',A,P1link,levi)
print("P1 sparse color/spin block check",np.max(abs(P1full-P1pred)))
Xlin=linearclover(x)@A;Ylin=linearclover(y)@A
W1end=np.einsum('pa,pi,aibj,qb,qj',K0,Xlin,P1pred,J0,Ylin)
print("W1 end directional check",W1end,R[0]@P[1]@Trow[0],abs(W1end-R[0]@P[1]@Trow[0]))
# Gauge cubic sparse paths, calculate actual Wick coefficient
cx=(linearclover(x)@cov).T@K0;cy=(linearclover(y)@cov).T@J0
pc=np.einsum('lk,lab->kab',cov,P1link)
s1direct=0.;EWS=0j
perms=list(itertools.permutations(range(3)))
for u0 in sites:
 for m,n in planes:
  used=[];u=u0
  for mu,sgn in leaves(m,n)[0]:
   v=nb(u,mu,sgn);used.append((4*ix[u if sgn==1 else v]+mu,sgn));u=v
  for i,j,k in itertools.combinations(range(4),3):
   ls=[used[i][0],used[j][0],used[k][0]];weight=-.5*used[i][1]*used[j][1]*used[k][1]
   s1direct+=weight*np.einsum('abc,a,b,c',levi,A[ls[0]],A[ls[1]],A[ls[2]])
   for pi in perms:
    sign=(-1)**((pi[0]>pi[1])+(pi[0]>pi[2])+(pi[1]>pi[2]))
    EWS+=6*weight*sign*(cx[ls[pi[0]]]@pc[ls[pi[2]]]@cy[ls[pi[1]]])
print("Wilson cubic sparse check",s1direct,sg[1],abs(s1direct-sg[1]))
print("Exact E W1 S1 (end part)",EWS,"contribution",-EWS)

# Exact W2 terms F1(x)P1F0(y) and F0(x)P1F1(y), color factors -12.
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
# exact F0 P2 F0: internal contraction of the F0s zero by odd time separation.
# External pairings color factors 0 and +6, so only ordered product ad^b ad^a remains.
def spinH(a,odd):
 h=np.zeros((4*V,4*V),complex)
 for u in sites:
  i=ix[u]
  for m in range(4):
   j=ix[nb(u,m)];sgn=-1 if u[m]==shape[m]-1 else 1
   b=a[4*i+m]*sgn
   h[4*i:4*i+4,4*j:4*j+4]+=b*ch4@(G[m]-e4)/2
   h[4*j:4*j+4,4*i:4*i+4]+=b*ch4@((-G[m]-e4)*(-1 if odd else 1))/2
 return UU.conj().T@h@UU
def p2ordered(u,v): # color order v then u, where u pairs with F(x) and v with F(y)
 hu=spinH(u,True);hv=spinH(v,True);h2=spinH(u*v/2,False)
 su=div*hu;sv=div*hv
 s2=np.zeros_like(hu);s2[~opp]=-(sv@su)[~opp]/(ss[:,None]+ss[None,:])[~opp]
 s2[opp]=(ssdif*h2-(hv@su-sv@hu))[opp]/dif[opp]
 d1u=ch0@UU@su@UU.conj().T/2;d1v=ch0@UU@sv@UU.conj().T/2
 d2=ch0@UU@s2@UU.conj().T/2
 return ((is0@d2@is0-is0@d1v@is0@d1u@is0)@ci0)[sx,sy]
cross02=0j
for p0 in range(6):
 u=cov@LX[p0]
 if np.linalg.norm(u)<1e-12:continue
 for q0 in range(6):
  v=cov@LY[q0]
  if np.linalg.norm(v)<1e-12:continue
  cross02+=6*(K0[p0]@p2ordered(u,v)@J0[q0])
print("Exact F0 P2 F0",cross02)
print("TOTAL deterministic coefficient",c11+cross10+cross01+cross02-EWS)
# Independently test ordered P2 color contraction for u,v chosen from clover, a=0,b=1.
u=cov@LX[planes.index((0,3))];v=cov@LY[planes.index((1,3))]
adtest=np.einsum('l,ij->lij',u,levi[:,:,0])+np.einsum('l,ij->lij',v,levi[:,:,1])
hh1=build(adtest);hh2=build(adtest@adtest/2)
bb=U.conj().T@hh1@U;cc=U.conj().T@hh2@U
ss1=div0 if False else np.zeros_like(bb);ss1[op]=ds[op]*bb[op]/de[op]
ss2=np.zeros_like(bb);ss2[~op]=-(ss1@ss1)[~op]/(s[:,None]+s[None,:])[~op];ss2[op]=(ds*cc-(bb@ss1-ss1@bb))[op]/de[op]
dd1=bigCh@U@ss1@U.conj().T/2;dd2=bigCh@U@ss2@U.conj().T/2
pp2=(I@dd2@I-I@dd1@I@dd1@I)@bigC
i0=[12*ix[x]+3*j for j in range(4)];j1=[12*ix[y]+3*j+1 for j in range(4)]
print("P2 ordered color block check",np.max(abs(pp2[np.ix_(i0,j1)]-p2ordered(u,v))))

```

Independent root replay: OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2 python3 -I -B -W error check_overlap_np_literal_overlap_KJ_deterministic_Wick_dec26.py. All directional residuals reproduced (quadratic clover 1.39e−16, P1 sparse check1.32e−16, Wilson cubic4.996e−16, ordered P2 block3.20e−20). Total −0.008609094381741882−6.16e−19i. Finite deterministic double-precision replay, no interval-certification or physical continuum coefficient.
