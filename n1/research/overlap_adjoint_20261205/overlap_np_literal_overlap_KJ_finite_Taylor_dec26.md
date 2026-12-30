# Literal finite-volume perturbative K–S directional test

Research-only, December 26. This tests a formal Taylor expansion of the literal overlap stencil, not the full interacting gauge integral, no continuum coefficient, no grade. No repo writes. Source donor pilot pilot_overlap_gauge_neutral_v2.py (actual Wilson action, centered field-order overlap, clover, AP shifts) and cubic-rest spin rows. Code below was executed unchanged at shape (2,2,2,4); 384 spin-color, 279 transverse gauge modes, no harmonic zero modes. This anisotropic tiny box is only a nondegenerate regression, not a continuum or physical Ward-current normalization. At 2⁴ the linear periodic clover is degenerate (sin p=0), so W0/W1 vanish almost exactly and that test is weaker.

## Exact finite Taylor algorithm

Choose canonical SU2 antihermitian link algebra t(A)=i A·σ/2 and U(g)=exp(g t(A)), with all-axis AP spin and periodic gauge. Gaussian on real transverse lattice one-forms: dω=ω_x−ω_{x+μ}, c plaquette incidence, A=(cᵀc)^−1/2 ξ on positive eigenvalues only (remove exact gradients AND harmonic toron modes). Thus S0=½||cA||². This is a formal identity-sector gauge-fixed prescription with harmonic variables explicitly removed, not the full finite-volume massless integrand over torons. Use Faddeev–Popov determinant of the local linear log-link divergence slice, site constants removed. The gauge restriction fixing harmonic mean is an extra prescription, not proven equivalent to full lattice gauge fixing.

For H=H0+gH1+g²H2 and S=sign H=S0+gS1+g²S2, diagonalize H0=U diag(e) U†, s_i=sign e_i. In its eigenbasis:
- S1 same-sign zero; opposite (s_i−s_j)H1_ij/(e_i−e_j).
- S2 same-sign =−(S1²)_ij/(s_i+s_j); opposite =[(s_i−s_j)H2_ij−[H1,S1]_ij]/(e_i−e_j).
These follow S²=1,[H,S]=0, valid through degeneracies within signs. Build adjoint shift coefficients e^{g ad t}=I+g ad t+g²(ad t)²/2 and actual Wilson H. D_j as usual. Centered field-order propagator P=−(D^-1−I)C^-1, so P1=D0^-1 D1 D0^-1 C^-1 and P2=(D0^-1 D2 D0^-1−D0^-1 D1 D0^-1 D1 D0^-1)C^-1. AP free D0 invertible. K highest curvature × plus spin, literal S gamma(F)gamma_mu X with projected indices −,dot−,−, not physically fitted J. F/g clover requires fundamental four-edge Taylor through g³. Keep each coefficient of K(g) P(g) S(g)ᵀ, including nonzero W0 and W1. Do not use conjugate transpose for field-order two odd insertions.

Log Pf relative to free: ell1=½ Tr(D0^-1 D1), ell2=½ Tr(D0^-1 D2−½ D0^-1 D1 D0^-1 D1). ell1 zero by color. Wilson S_g=(4/g²) ∑_p (1−ReTr U_p/2), Taylor through g² requires edge series through g⁴. Haar log Jacobian in these coordinates =−g² Σ|A|²/12+O(g⁴). Infinitesimal gauge change of A on a link (gauge transform exp(g ω_x) U exp(−g ω_y)) is
δA=ω_x−ω_y−g/2[t(A),ω_x+ω_y]+g²/12[t(A),[t(A),ω_x−ω_y]]+...
from inverse left exponential derivative F(z)=z/(exp z−1). Put Q(g)=dᵀ δA, restrict site mean-zero. log FP coefficients Tr(Q0^-1 Q1), Tr(Q0^-1 Q2−½ Q0^-1Q1Q0^-1Q1). Trace first zero by color. Total exponent S1=S_g1−ell1−FP1, S2=S_g2+Σ|A|²/12−ell2−FP2 + collar contribution if in actual donor bare convention. IMPORTANT: code prints S2 for Wilson/Pf/FP/Haar ONLY. If β_bare=4/g² and donor Step §2 β_N=β_bare+2κ, the quadratic collar contributes +(κ/2) S0 to S2 (since S(U)=g²||cA||²/8 at small g). If using β_N to define g, this quadratic part already absorbed; remaining collar order must still be checked from actual source. Do not claim this regression includes actual donor collar or the fitted RG scalar/graph source transfers. Toron constraint also changes finite-volume theory.

The normalized degree2 coefficient of W(g) after Gaussian integration is exactly E W2−Cov(W1,S1)−Cov(W0,S2)+½ cum(W0,S1,S1) with the common Gaussian covariance. Since E S1=0 by odd parity, the last term =½ Cov(W0,S1²). This is a finite Gaussian polynomial problem (degree at most8; W0 degree2, W1 degree3, W2 degree4; S1 cubic, S2 quartic+quadratic). Deterministic exact algorithm apply exp(½ Σ_cov ∂_A∂_A) to each polynomial and evaluate at zero, or equivalent Wick pair sums. The directional run below is NOT this expectation; many samples or exact Wick contractions are necessary, including disconnected normalization terms. No physical scalar κ inferred.

## Executed result
Seed845 at 2³×4: Hgap=2.9592835810176483. W0=.00176243734+.00213320020i; W1=−.01133985770−.02585860036i; W2=−.03480200347+.01695570630i. Wilson S0=170.55278865 (exact quadratic comparison ≤1e−9), S1=.39106621, S2=−15.90973555. ell2=.78785691, FP2=−2.40479914, total S2 without collar=−10.04837616. At g=.02,.01,.005 D Taylor remainder norm/g³=.33770043,.33771486,.33772318; pair remainder/g³=.03936342,.03941609,.03944171. Exact local FP using dexp eigenvalues confirms expansion; log Pf remainder/g³=.00108808,.00111217,.00112417 at .03,.015,.0075. These stable O(g³) directional remainders check literal sign and stencil derivatives; not a Monte Carlo coefficient or continuum.

## Reproducible Python regression (run in read-only stdin)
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
print("shape",shape,"transverse modes",sum(keep)*3,"Hgap",min(abs(e)),"W0,W1,W2",W,"gauge S0,S1,S2",sg,"pf",pf1,pf2,"FP",fp1,fp2,"total S1,S2",sg[1]-pf1-fp1,sg[2]+np.sum(A*A)/12-pf2-fp2)
def val(g):
 h=build([expm(g*b)for b in ad],True);ee,uu=np.linalg.eigh(h);D=(eN+bigCh@((uu*np.sign(ee))@uu.conj().T))/2
 fund=[expm(g*t)for t in T]
 def pmat(x0,steps):
  v=e2.copy()
  for m,sg in steps:
   y0=nb(x0,m,sg);q=fund[4*ix[x0 if sg==1 else y0]+m];v=v@(q if sg==1 else q.conj().T);x0=y0
  return v
 def rawrow(x0,k):
  a=np.zeros(N,complex)
  for j,(m,n) in enumerate(planes):
   mat=sum((q-q.conj().T for q in [pmat(x0,s)for s in leaves(m,n)]),z.copy())/8
   f=np.array([(1j*np.trace(s@mat)/g).real for s in p])
   for b in range(4):a[12*ix[x0]+3*b:12*ix[x0]+3*b+3]+=k[4*j+b]*f
  return a
 w=rawrow(x,K)@(-(np.linalg.inv(D)-eN)@bigC)@rawrow(y,J)
 return D,w
for g in [.02,.01,.005]:
 D,w=val(g)
 print(g,"D remainder/g³",np.linalg.norm(D-D0-g*D1-g*g*D2)/g**3,"W remainder/g³",abs(w-W[0]-g*W[1]-g*g*W[2])/g**3)
# exact finite-g Faddeev-Popov matrix in the chosen mean-zero linear slice
def fp_exact(g):
 Q=np.zeros((3*V,3*V))
 for x0 in sites:
  for mu in range(4):
   l=4*ix[x0]+mu;i=ix[x0];j=ix[nb(x0,mu)];b=g*ad[l]
   ee,uu=np.linalg.eigh(1j*b);zz=-1j*ee
   fv=np.array([1 if abs(t)<1e-12 else t/np.expm1(t) for t in zz]);gv=np.array([1 if abs(t)<1e-12 else -t/np.expm1(-t) for t in zz])
   F=(uu*fv)@uu.conj().T;J=(uu*gv)@uu.conj().T
   assert max(abs(F.imag).ravel())<1e-10 and max(abs(J.imag).ravel())<1e-10
   for v,sign in[(i,1),(j,-1)]:
    Q[3*v:3*v+3,3*i:3*i+3]+=sign*F.real
    Q[3*v:3*v+3,3*j:3*j+3]-=sign*J.real
 return qq.T@Q@qq
Q0=qq.T@q0@qq;base=np.linalg.slogdet(Q0)[1]
basepf=.5*np.linalg.slogdet(D0)[1]
for g in [.03,.015,.0075]:
 D,w=val(g);fp=np.linalg.slogdet(fp_exact(g))[1];pf=.5*np.linalg.slogdet(D)[1]
 print("log FP residual/g³",g,(fp-base-g*fp1-g*g*fp2)/g**3,"log Pf", (pf-basepf-g*pf1-g*g*pf2)/g**3)

```

Independent sign audit: code variable bigC is the donor C^{-1}, NOT C (the pilot defines Ci=JS@CHI with C=−Ci; JS=diag(ε,ε), CHI=diag(+,+,−,−), Words C=−Jspin Γ). Thus bigC=diag(ε,−ε) with color/site identity, and P=−(D^{-1}−I) bigC is exactly the field-order centered propagator. Flat adjoint holonomy can cancel AP charged modes, reinforcing why the toron-free formal expansion does not represent the actual unrestricted gauge integral.
