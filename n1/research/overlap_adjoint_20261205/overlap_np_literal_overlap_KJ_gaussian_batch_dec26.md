# Finite formal Gaussian batch of the literal overlap K–S Taylor coefficient

December 26; companion overlap_np_literal_overlap_KJ_finite_Taylor_dec26.md gives full derivation and direct Taylor checks. No repository writes, no physical Ward fit, no continuum or score claim. Geometry 2×2×2×4 AP spin, 384 spin-color, 279 real transverse Gaussian directions, periodic gauge, remove harmonic torons and gradients, site-constant FP modes removed. Wilson + Haar + local log-link Landau FP + log Pf, actual bare K highest and raw S highest projection, centered field-order propagator. Not the actual full gauge integral: harmonic constraint is extra, small anisotropic box, actual donor collar slope retained as a separate linear parameter, no fitted RG source/physical normalization.

## Sampling and connected coefficient

16 independent Gaussian vectors seeds 846–861. Explicit antithetic A→−A run at seed846 checked W0 even, W1 odd, W2 even, total action S1 odd, S2 even, Wilson S0/S2, Pf/FP/Haar even: maximum numerical difference 0.0. Because the order2 sample terms are already even, antithetic duplicates do not add independent samples; count is 16, not 32. W1 sample mean from one representative can be nonzero (antithetic average would be exactly zero); it is not a physical first-order estimate.

Total order2 normalized coefficient estimator
  mean(W2) − mean(W1 S1) − Cov_unbiased(W0,S2) + 1/2 Cov_unbiased(W0,S1²),
because exact E S1=0 by parity. Here Cov_unbiased=(sum xy−sum x sum y/n)/(n−1), equivalent to subtracting pairwise independent (i≠j) products in the U-statistic; no conjugation in this connected expectation. S2 includes Wilson quartic−logPf2−logFP2+Haar; if g is defined with bare beta, add (κ/2)S0 for actual quadratic collar slope convention from Step, so coefficient is affine in κ. If use effective beta_N to define g, this quadratic correction is already absorbed; actual higher source normalizers not addressed. Report real/imag jackknife standard errors from leave-one-independent-vector-out, approximate descriptive uncertainty for this finite batch only; no reliable significance interval at n=16.

Results, complex value (SE real,SE imag):
- mean W0 = .00411324−.00727461i (.00572628,.00743743)
- mean W1 (one representative) = .000114136+.0152114i (.00773286,.0100052); parity makes antithetic mean zero.
- mean W2 = −.01698423+.00812913i (.00797180,.00985497)
- −E W1S1 = −.00518349−.00948824i (.00575471,.00760962)
- −Cov(W0,S2_no_collar) = +.00653928−.01064258i (.00868665,.00997011)
- +½Cov(W0,S1²) = −.00309084−.00682782i (.00246323,.00476929)
- TOTAL no collar = −.01871928−.01882952i (.01145290,.01921469)
- coefficient multiplying κ from −½Cov(W0,S0) = −.01314277+.04483308i (.03381752,.03735103)
- mean Wilson S2 −11.97002233 (SE .47769829), logPf2 .65237311 (.01310176), logFP2 −2.13532917 (.04403113), Haar S2 3.86275207 (.08526620).

No comparison to continuum one-loop. The tree coefficient in such tiny finite geometry is not expected to satisfy separated continuum same-duality vanishing. The order2 complex sampling error is comparable to total coefficient. This is a literal finite formal perturbative Wick test with correct common denominator subtraction, distinct from actual gauge averaging, matched current and continuum κ. It can be extended to larger shapes and exact Wick contractions independent of the full hierarchy, but not taken as evidence for a physical result now.

## Reproducible code executed (Python stdin)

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

def sample(seed,sign=1):
 A=(E[:,keep]/np.sqrt(ev[keep]))@np.random.default_rng(seed).normal(size=(sum(keep),3));A*=sign;assert np.linalg.norm(d.T@A)<1e-10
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
 return W[0], W[1], W[2], float(np.real(sg[1]-pf1-fp1)), float(np.real(sg[2]+np.sum(A*A)/12-pf2-fp2)), sg[0], sg[2], pf2.real, fp2, np.sum(A*A)/12

def compute(z):
 w0,w1,w2,s1,s2,s0,sg2,pf2,fp2,haar=z.T
 s1,s2,s0=s1.real,s2.real,s0.real
 def cov(a,b):return (np.dot(a,b)-np.sum(a)*np.sum(b)/len(a))/(len(a)-1)
 return np.array([w0.mean(),w1.mean(),w2.mean(),-(w1*s1).mean(),-cov(w0,s2),.5*cov(w0,s1*s1),w2.mean()-(w1*s1).mean()-cov(w0,s2)+.5*cov(w0,s1*s1),-.5*cov(w0,s0),sg2.mean(),pf2.mean(),fp2.mean(),haar.mean()])
a=np.array(sample(846));b=np.array(sample(846,-1));parity=np.array([1,-1,1,-1,1,1,1,1,1,1])
print("antithetic parity maximum error",max(abs(b-a*parity)),flush=True)
Z=np.array([sample(k)for k in range(846,862)])
print("independent seeds",len(Z),flush=True)
v=compute(Z);loo=np.array([compute(np.delete(Z,j,axis=0))for j in range(len(Z))])
se=np.sqrt((len(Z)-1)*np.sum((loo.real-loo.real.mean(0))**2,axis=0)/len(Z))+1j*np.sqrt((len(Z)-1)*np.sum((loo.imag-loo.imag.mean(0))**2,axis=0)/len(Z))
names=["W0","W1","W2","-E W1 S1","-Cov(W0,S2_no_collar)","+.5 Cov(W0,S1²)","total_no_collar","coefficient multiplying collar slope κ","mean Wilson S2","mean logPf2","mean logFP2","mean Haar S2"]
for k,t,u in zip(names,v,se):print(k,t,"jackknife SE(real,imag)",u)

```
