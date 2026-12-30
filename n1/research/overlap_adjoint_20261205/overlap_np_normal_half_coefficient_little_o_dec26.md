# N² normal protected half-coefficient tends to zero: fixed-volume coefficient sequence

December 27, 2026. Equal-extent N^4, N even, x=0,y=e4 fixed *lattice* separation, all-axis AP adjoint half-overlap, trivial center, conventions of np-N4-protected-ratio-full-half-coefficient-dec27.md. The normal coefficient is
H_n=-4D/(sqrt(c) M0) [G2_avg-G0 m_avg/M0], c=2, D=3sqrt(pi)/4.
The actual raw R coefficient is -H_n/4. Here prove N²H_n→0. Neither the simultaneous β=4 log N limit nor a continuum Q action follows.

## 1. Discrete angular jets and exact continuum shift symmetry

Let δ=2θ/N where θ is a fundamental one-axis Cartan holonomy in direction e_mu. Color weights w_a,w_b∈{1,0,-1}; charged perturbation color c=w_a-w_b. For AP fermion q and periodic nonzero gauge transfer k, p=q+k modulo 2π, shifted p'=p+w_a δ e_mu, q'=q+w_b δ e_mu, k'=k+c δ e_mu. Use the scalar axial response of the N4 memo, with R positive smooth, W=3-∑cos p, U=sin p/(R+W), b=(exp(i q'_nu)+exp(-i p'_nu))/2:
z_xy(k,δ)=T (1/V)∑_q exp(-i q4) [-b/(R_p'+R_q')](U_p',α U_q',β-U_p',β U_q',α),
z0 same without exp(-i q4). T is adjoint transition constant, independent of momenta and θ. Gauge covariance 1/hat k'^2. G_N is the sum of 8 absolute-square cross contractions with this gauge covariance and 4 singleton contractions with cos k4. The latter exist only c=0 and sum two a=b transitions coherently.

Replace both sums by independent Haar momentum integrals. Shift q→q' and k→k' simultaneously in each cross component. Phase exp(-iq4) differs from exp(-iq'4) only by exp(i w_b δ δ_mu4), which disappears in the squared modulus. Thus each cross integral independent of δ. For singlet c=0 there is no k shift, and both a=b terms independently shift q. No phase factor is present, so both terms individually independent of δ after q integration, and the coherent square and cos k4 remain unchanged. This is actual integral invariance, not a formal integration-by-parts requiring an unjustified distribution contact at the massless pole.

## 2. Derivative bounds and uniform convergence

Distance d is shortest Euclidean distance to 2πZ^4, bounded above and below by constants times the usual chordal distance. R=(W²+∑sin²)^{1/2} strictly positive on the compact torus (simultaneous zeros impossible); R+W vanishes only at p=0, quadratically. Therefore |∂^j U(p)|≤C_j d(p)^(-1-j) for j≤2, with a global constant after adjusting the regular region. Derivatives of b,R are uniformly bounded. Write a_m(k) for any absolute size of axial Fourier jet of δ derivative order m≤2 at δ=0; suppress bounded T and phases. The derivative integrand is bounded by finite sums of d(p)^(-1-i)d(q)^(-1-j), i+j≤m. The AP momenta satisfy d(q),d(p)≥C/N, and shell count #(q: d(q)<r)≤C (Nr)^4 for r≥C/N. Let K=d(k)>0 be a nonzero periodic momentum; K≥C/N.

Split the AP q sum into d(q)<K/2, d(p)<K/2, and complement. In each near ball the other denominator distance ≥K/2. For a<4, normalized AP sum of d^-a over radius r≥C/N ≤C_a r^(4-a) by dyadic shells (empty smaller ball). Thus each near term ≤C K^(2-i-j). In complement with d(q)≤2K, both distances ≥K/2, same bound by counting. For d(q)>2K, distances comparable, radial summation ≤C for i+j<2, ≤C(1+|log K|) for i+j=2. The same bounds hold for continuous q integrals. Consequently a_0,a_1≤C, a_2≤C(1+|log K|).

Improve a_0≤C K using wedge vanishing at p=q. If d(q)>2K, mean-value derivative of U along the short k path yields |U(p)-U(q)|≤C K d(q)^-2 and wedge dominated by C K d(q)^-3, AP sum uniformly finite. Near d(q)≤2K the above undifferentiated product bound is C K². Both z versions obey this. These estimates are independent of N and component.

The gauge covariance λ(k)^-1 has δ derivative orders j≤2 bounded C K^-2-j. Coefficients of the δ² Taylor of squared response × covariance are then bounded by C[K^-4 a0²+K^-3 a0 a1+K^-2(a1²+a0 a2)]≤C K^-2(1+K|log K|). In four dimensions this is locally integrable; normalized P nonzero sums over K<ε have uniform O(ε²(1+ε|log ε|)) tail by same shells. Singleton coherent squares obey same estimates (c=0 eliminates gauge covariance derivatives and simplifies further). G0 also uniformly integrable and bounded.

On K≥ε, excise both d(p),d(q)<η for η<ε/4. Each q derivative order≤2 has tail uniformly ≤C_ε η because singular powers at most 3 and the other denominator ≥ε/2. Replace excision by smooth cutoff; Riemann sums of the jointly smooth function on compact torus converge uniformly in k (uniform continuity). Restoring q tails and then k tails proves convergence of every second derivative term and the zeroth. This does not differentiate a moving sequence of lattice sums at finite nonzero δ; only Taylor jets at 0 are compared.

## 3. Why limiting δ² coefficient is zero rigorously

To avoid assuming differentiation under moving singular sets, smoothly regularize U(p)→χ(d(p)/η) U(p), and λ^-1(k)→χ(d(k)/η) λ^-1(k) using a smooth radial cutoff near zero (choose χ=0 below1, χ=1 above2). Derivative bounds through order2 remain uniform, including a0≤C K because the regularized wedge also vanishes at p=q and |∂U_η|≤C d^-2. All smoothed integral cross and singleton sectors are exactly independent of δ by the same change of variables of §1. Their δ² Taylor coefficients are therefore zero. Passing η→0 in the differentiated terms is justified by the same tail bounds as §2 and locally unchanged integrands. Thus the limiting unregularized derivative coefficient is rigorously zero. No ambiguous surface delta at the pole.

Since θ-jet coefficient G2_mu=(4/N²)[δ²]G_N, §§2–3 prove N² G2_mu→0 for each axis. G0 converges to a finite nonnegative integral. This is stronger than an O(N^-2) estimate for the normal coefficient.

## 4. Scalar denominator cancellation

M0=3 A², A=(1/V)∑ sin² q4/(R+W). A→strictly positive finite integral (integrand nonnegative, positive on open set and bounded near 0). For axis μ, let separate free spin block q(δ) be the Fourier mean of U(q+δ e_mu) with phase exp(-i q4) in conventions of the harmonic N4 memo. Its δ derivative orders ≤2 obey d^-1-j, uniform integrability and Riemann convergence as above. In the continuum integral shift q to q+δ e_mu; block differs from q(0) by only exp(iδ δ_mu4). Opposite color weights produce opposite phases, canceling in the actual mixed-color Wick contraction M (equivalently m_mu=(8/N²)(A C_mu+B_mu²), with limiting B_s=C_s=0 and B_t=±A,C_t=-A). This shift invariance and differentiation may again be proved using smooth U cutoff and then tail removal. Hence N² m_mu→0, and N² m_avg→0 separately.

Combining G0 bounded, M0→positive, N²G2_avg→0, N²m_avg→0 gives N²H_n→0 as claimed. There is no asserted convergence rate stronger than little-o, no bound on the full harmonic contribution, and no exchange of weak coupling and volume limits.

## 5. Reproducible finite numerical jets (pending N6 completion)

N4 exact certificates in previous memo. Independent direct spin-projector replay on N6 by root's algorithm: G0=0.00010853878688831427, residual reality 3.20e-18 and transverse 3.54e-18; harmonic leading term 2.2586127044303925e-06. This is numerical, not interval. Scalar analytic jet general-N implementation follows. N6 is currently executing; outputs to append.
```python
import numpy as np,itertools,time
import sys
N=int(sys.argv[1]);V=N**4
ks=np.array(list(itertools.product(range(N),repeat=4)),int)
klist=ks[1:]
strides=np.array([N**3,N**2,N,1])
weights=[1,0,-1]
# Exact adjoint generators in complex roots (+,0,-), h=iσ vector.
trans=[[(0,1,-2j),(1,2,2j)],[(0,0,2j),(2,2,-2j)],[(1,0,-2j),(2,1,2j)]]
def mul(a,b):return np.stack([a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[0]*b[2]+a[1]*b[1]+a[2]*b[0]])
def inv(a):
 R=1/a[0];return np.stack([R,-a[1]*R**2,a[1]**2*R**3-a[2]*R**2])
def sqrt(a):
 r0=np.sqrt(a[0]);r1=a[1]/(2*r0);r2=(a[2]-r1*r1)/(2*r0)
 return np.stack([r0,r1,r2])
def norm2(a):return mul(a,a.conj()).real
def data(axis,w,AP=True,dtype=np.complex128):
 rt=np.empty((),dtype=dtype).real.dtype.type
 pp=(np.arange(N,dtype=rt)+(rt(.5) if AP else rt(0)))*rt(2)*np.arccos(rt(-1))/N
 sn=np.sin(pp);cs=np.cos(pp)
 kk=ks if AP else klist;sb,cb=sn[kk],cs[kk];lam=np.zeros(4,dtype=rt);lam[axis]=rt(2*w)/N
 ss=np.stack([sb,cb*lam,-sb*lam**2/2]);cc=np.stack([cb,-sb*lam,-cb*lam**2/2])
 if not AP:
  L=-2*cc.sum(axis=-1);L[0]+=8;return inv(L)
 W=-cc.sum(axis=-1);W[0]+=3
 R=sqrt(mul(W,W)+mul(ss,ss).sum(axis=-1))
 U=mul(ss,inv(R+W)[...,None]);E=cc+1j*ss
 return U,R,E
def run(axis,dtype=np.complex128,bs=32):
 rt=np.empty((),dtype=dtype).real.dtype
 flat=[data(axis,w,True,dtype) for w in weights];cov=[data(axis,w,False,dtype) for w in weights]
 phase=flat[1][2][0,:,3].conj()
 cosk=np.cos(2*np.arccos(rt.type(-1))*klist[:,3]/N)
 Ctot=np.zeros(3,dtype=rt);Atot=np.zeros(3,dtype=rt)
 for start in range(0,len(klist),bs):
  sl=slice(start,min(start+bs,len(klist)));pi=((klist[sl,None,:]+ks[None,:,:])%N)@strides;nb=len(pi)
  for c in range(3):
   for a,b,T in trans[c]:
    Up,Rp,Ep=[x[:,pi] for x in flat[a]];Uq,Rq,Eq=[x[:,None] for x in flat[b]]
    invR=inv(Rp+Rq)
    for mu in range(4):
     fac=-mul((Eq[...,mu]+Ep[...,mu].conj())/2,invR)*T
     for nu,rho in itertools.combinations([x for x in range(4) if x!=mu],2):
      wedge=mul(Up[...,nu],Uq[...,rho])-mul(Up[...,rho],Uq[...,nu]);resp=mul(fac,wedge)
      xy=np.einsum('ikq,q->ik',resp,phase,optimize=False)/V
      Ctot+=8*np.sum(mul(norm2(xy),cov[c][:,sl]),axis=1)/V
   # singleton: only color c=0 (index1), coherent sum a=b, both transitions.
   if c==1:
    for mu in range(4):
     for nu,rho in itertools.combinations([x for x in range(4) if x!=mu],2):
      accum=np.zeros((3,nb),dtype=dtype)
      for a,b,T in trans[c]:
       Up,Rp,Ep=[x[:,pi] for x in flat[a]];Uq,Rq,Eq=[x[:,None] for x in flat[b]]
       fac=-mul((Eq[...,mu]+Ep[...,mu].conj())/2,inv(Rp+Rq))*T
       wedge=mul(Up[...,nu],Uq[...,rho])-mul(Up[...,rho],Uq[...,nu]);accum+=mul(fac,wedge).sum(axis=2)/V
      Atot+=4*np.sum(mul(norm2(accum),cov[c][:,sl])*cosk[sl][None,:],axis=1)/V
 return Ctot,Atot,Ctot+Atot
for dtype in [np.complex128]:
 for axis in [0,3]:
  t=time.time();r=run(axis,dtype);print(dtype,axis,'cross',list(r[0]),'ax',list(r[1]),'sum',list(r[2]),'time',time.time()-t,flush=True)

for axis in [0,3]:
 u,R,E=data(axis,1)
 phase=data(axis,0)[2][0,:,3].conj()
 A=np.mean(u[0,:,3]*phase)*1j
 B=np.mean(u[1,:,axis]*phase)
 C=np.mean(u[2,:,3]*phase)*1j
 M0=3*A.real**2
 m=4*A.real*C.real+2*B.real**2
 print("M",axis,A,B,C,M0,m,flush=True)

```

## 6. Executed N6 scalar jet check (binary64, numerical not interval)

G0=0.00010853878688831454, matches independent spin-projector value to 2.7e-19 absolute. Spatial cross G2s=1.2423353489737604e-5, singleton=1.5410229410704052e-6, total=1.396437643080801e-5. Temporal cross=-1.0489559867351341e-5, singleton=2.3993361059928823e-6, total=-8.090223761358459e-6. Odd coefficients <5e-23. A=.09801347436785622, M0=.028819923472975226, m_s=.0001540811160482656, m_t=-.0005128542252688488. Imaginary residues <3e-18. Combined {"g":0.000008450726382766392,"m":-0.000012652719281013006,"H":-0.001108726441680824,"N2H":-0.03991415190050967,"Rcoef":0.000277181610420206,"N2Rcoef":0.009978537975127417}. Compare N4 H_normal≈−.0033026245 and N²H≈−.05284199. Finite values support dilution, but only §§1–4 prove the limit. This is strictly the normal contribution, not full harmonic plus normal.
