# Exact soft external residue: accelerated complete conditional W4 momentum sums and stationary Cauchy criterion

Research only. No repository grade, physical current endpoint or nonperturbative correction. The setting is the ideal finite L=3,J=6,κ=1 centered linear cover of np-axial-W4-second-generation-full-p-block-dec27.md, not the actual interacting measured current or admitted physical period.

## 1. Principal external pole residue

Let external q=ε e_1 and other momentum q+p, p≠0 modulo 2π. For any fixed p, in the centered free spin source alias sum the only incoming pole is the **principal spin alias** at each generation. The bare centered K(q)~−2iγ_1/ε. All nonprincipal incoming aliases remain bounded, as do all outgoing propagators when p≠0. A gauge derivative of K has one incoming pole at most because it is −D_out^-1 δD D_in^-1. Path endpoint derivatives multiplying K have the same property. In the general graph extraction C=(1−H_out)P_-δK P_+H_in, P_+H_in=ε P_+H'_0+O(ε²), H'_0=iΓγ_1/2, H_0=P_-. Hence only the principal incoming spin residue survives in the soft limit. This removes 81 spin aliases at each of two levels, without dropping any of the 81 gauge aliases.

Define R_{j+1}^{pre}(ell)=lim_{ε→0} ε δK_{j+1}(ε e_1,ell), derivative with respect to the incoming gauge field on that level (ell is its fine gauge momentum). For one generation, fix final coarser p and ell ∈ alias(p). With R0=−2iγ_1, w=box spin path weight, and M_ν=exact pathmoment, one has

 R_1^{pre}(ell)_ν = L^-2 [w(ell)(−D_f(ell)^-1 Γ δP_f(ell,0)_ν R0)+ M_ν(0,ell)R0].

The denominator of δP is ω(ell)+1, the gauge vertex is the anti-Hermitian color-stripped midpoint kernel. The L^-2 follows from the original normalized L^-3 source transfer and principal bare momentum ε/L, so the incoming pole residue is L R0. The pathmoment multiplying outgoing K is regular and drops. First stationary derivative at level1:
 R_1^{stat}(p)_α = Σ_{ell,ν} R_1^{pre}(ell)_ν A_1(p)_{ellν,α},
 A_1 = κ C_alt Q†, with first stationary gauge Schur Hessian K1.

For second generation, with ell an intermediate gauge momentum:
 R_2^{pre}(ell)_ν=L^-2[w(ell)R_1^{stat}(ell)_ν+M_ν(0,ell)R0].
All final same-p gauge aliases are retained including covariance off-diagonal terms. The forward graph is (1−H_2(p))P_- R_2^{pre}(ell) P_+ H'_0.
The reverse graph is −H'_0 P_- R_2^{pre}(ell)† P_+ H_2(p): K is anti-Hermitian in the full spin-color space and the omitted color adjoint generator is anti-Hermitian, so the stripped reverse source derivative is the Hermitian adjoint of the forward derivative (exact same link Fourier conjugation). Explicit finite-q direct check gives reverse derivative adjoint max error 1.33e−13. The opposite sign fails by 5.90. This avoids a second expensive full reverse alias computation.

Numeric validation: at p=πe1, soft complete second block +.10278381679923272; prior actual finite q=.02 block +.10285235575955581. Direct finite q=.001 rows: ell=(π/3,0,0,0), norm .15838608, forward/back difference 8.66e−5; ell=(−π/3,−2π/3,0,0), norm .08322153, differences 4.91e−5; ell=(.2,.1,.3,.4), norm .34293322, differences 2.87e−4. The soft formula is analytic; these numeric checks only validate implementation. B_0=−iH_0H'_0(1−H_0); B_p from exact chain-rule momentum derivative of free width M=L^j, not finite differences.

## 2. Exact stable harmonic subtraction

At p=0 only the principal gauge alias has a simultaneous incoming and outgoing spin pole. For ell≠0 fixed and final p=0, the two external spin aliases cannot both be principal through that nonzero gauge momentum; the derivative has at worst one pole, but both graph extraction factors vanish O(ε), so C=O(ε). The principal gauge mode's normalized conditional covariance is L²/κ times identity, decoupled from other aliases since Q_r(ell≠0)=0 at p=0. A uniform constant Cartan gauge field shifts free coarse momentum by the charge times L times fine shift before canonical Fourier normalization; the effective first derivative at a constant field follows from straight gauge path endpoint differences and exact stationarity (A_1 principal=L). Free slope H'_0 is independent of smooth width M. Thus the same Cν=γν/(2L), B_−=−γμ/2 pair contraction of the preceding one-generation note holds at every finite ideal generation. Its soft W4 scalar p=0 block is exactly −C_A/(2κ), or −1 here; divide by N_c^4 for periodic grid. No zero-mode finite-difference subtraction, and no toron sector interpretation. This proof uses the constant linear ideal Gaussian, not an interacting actual lattice expectation.

## 3. Quantitative Cauchy criterion

Fix L,J,κ and an ideal stationary sequence satisfying uniform transverse gauge precision K_s(k)≥c ρ(k)^2 P_T(k) and local derivative source row bounds, where ρ²=Σ|e^{ik_i}−1|². For p away 0 the fine alias quotient prior Γ_T is regular and the covariance C_s given by the exact quotient formula. Near p=0 only principal alias can have a transverse soft prior. On it A_0=P'_T Q_0 restricted to its fine transverse subspace has smallest singular value bounded below, since Q_0→I/L and principal fine/coarse gradient directions approach each other. The high alias K≥c′I on transverse. Using ||x_0||≤c_0^-1(||A x||+||A_h|| ||x_h||), the posterior energy Σ x_l†K_l x_l+κ||A x||²≥c_1 Σ||x_l||² uniformly in p. Thus Γ_*=posterior covariance is uniformly bounded, not merely O(ρ^-2). The root phase correction T=I−r d′†Q/|d′|² is bounded since r=L²d_0=O(ρ(p)), and rank correction rr†/(κ|d′|²) bounded. Hence C_s(p) uniformly bounded for p≠0, if the gauge precision and Q bounds are uniform in s. This stronger bound is valid for the ideal smooth conditional, not bare full Gaussian.

Likewise if actual ideal **local Dirac/projector** linear gauge derivative is uniformly bounded through the stationary classical row construction, then the amputated graph C_s(q,p) is bounded since D_out δK D_in=−δD and H are projectors. The soft limit C_s(0,p) inherits this bound. B_s(p) bounded by uniform first moments of free projector, with B_s(0)=B_0 common and nonzero. Therefore complete block |W_s(p)|≤C independent of p and s. The punctured ε-ball has integral O(ε⁴) and normalized grid contribution O((ε+1/N)^4), including the harmonic O(N^-4). On its complement, write Δ_s(ε)=sup of differences of transformed gauge C_s, forward/back graph C_s and B_s between consecutive generations. Finite-dimensional contraction and the fixed nonzero B_0 give |W_{s+1}(p)−W_s(p)|≤C Δ_s(ε). If sup bounds and Δ_s→0 uniformly for full tails on every compact punctured torus, stationarity and dominated convergence follow, with quantitative error C[ε⁴+Δ_{s,t}(ε)]. For grid approximation choose derivative bound L_s(ε) for p outside ball and compare each cell with integral; error ≤C[(ε+1/N)^4+L_s(ε)/N]. This is a genuine Cauchy prescription: uniform source row convergence (including gauge derivative, not only free band) and explicit stationary transverse precision lower bound are necessary suppliers. Pinned November Prop18.2, Tree and Loop(3),(4) provide candidate stationary cover limits and geometric age bounds; their constants must be mapped to actual fixed ideal L and derivative rows to claim a numerical certified limit. No use of isolated block extrapolation.

A direct residue recurrence for successive stationary generations is R_{j+1}^{stat}(p)_α=L^-2 Σ [w(ell)R_j^{stat}(ell)_ν+M_ν(0,ell) R0] A_{j+1}(p)_{ellν,α}. The regularized source difference after subtracting common soft Ward singular piece R~1/|p| can be tested by explicit operator norm bound L^-2 Σ|w(ell)| ||A_j(p)_ell||<1. Without subtraction a weighted 1/|p| norm has principal small-p dilation factor exactly 1, so an alleged contraction from mere L scaling would be false. The proof above instead uses bounded amputated projector rows and punctured compact convergence, sufficient for the W4 integral. It is not a numerical guarantee that the two computed generations coincide.

## 4. Reproducible code

Use body preceding 'q=np.array([.02...' in np-axial-W4-second-generation-full-p-block-dec27.md, same exact donor gamma/spec helper. Append these functions and grid loops (remove diagnostic loop in the first code block and final two-q loop in the analytic derivative function to run grids only).

```python

def R1soft(p):
 # lim kappa delta K1(kappa e1,p) for full first-level 81 gauge aliases.
 ell=alias(p);k=np.zeros((1,4));K,D,_,om,Eout=freek(ell);Ei=[PP,PM]
 w=weights(ell);R0=-2j*L*G[0]
 out=np.zeros((n,4,4,4),complex)
 for nu in range(4):
  theta=ell[:,nu]/2
  v=Gam@(np.cos(theta)[:,None,None]*G[nu]-1j*np.sin(theta)[:,None,None]*I)*np.exp(-1j*ell[:,nu,None,None]/2)
  dp=(Eout[0]@v@Ei[1]+Eout[1]@v@Ei[0])/(1+om[:,None,None])
  dK=-D@(Gam@dp)@R0
  ml=pathmom_all(k,ell,nu)[:,0]
  out[:,nu]=(w[:,None,None]*dK+ml[:,None,None]*R0)/L**3
 return out.reshape(-1,4,4)
def R2soft(ell):
 A,K=A1(ell);R=np.einsum('aij,av->vij',R1soft(ell),A)
 w=weights(ell[None])[0];R0=-2j*G[0]
 out=np.empty_like(R)
 for nu in range(4):
  ml=pathmom(np.zeros((1,4)),ell,nu)[0]
  out[nu]=(w*R[nu]+ml*R0)/L**2
 return out
def C2soft(ell):
 p=(L*ell+pi)%(2*pi)-pi
 _,_,H=coarse2(p);R=R2soft(ell);Hp=1j*Gam@G[0]/2
 f=(I-H)@PM@R@PP@Hp
 b=-Hp@PM@R.conj().transpose(0,2,1)@PP@H
 return f,b
for ell in [alias(np.array([pi,0.,0.,0.]))[40],alias(np.array([pi,0.,0.,0.]))[4],np.array([.2,.1,.3,.4])]:
 f,b=C2soft(ell)
 q=np.array([.001,0.,0.,0.]);qo=(q+L*ell+pi)%(2*pi)-pi
 fn=C2row(q,ell);bn=C2row(qo,-ell)
 print('soft test',ell,np.linalg.norm(f),np.linalg.norm(fn-f),np.linalg.norm(bn-b),flush=True)

```

```python

def coarse2_analytic_derivative(q,mu=0):
 M=L*L;k=(q+2*pi*np.array(list(it.product(range(-(M-1)//2,(M+1)//2),repeat=4))))/M
 K,D,_,om,E=freek(k)
 w=np.prod(B(k,M)**4,axis=1)
 wp=4*B(k[:,mu],M)**3*Bprime(k[:,mu],M)*np.prod(B(k[:,[j for j in range(4) if j!=mu]],M)**4,axis=1)
 v=1j*Gam@(np.cos(k[:,mu])[:,None,None]*G[mu]-1j*np.sin(k[:,mu])[:,None,None]*I)
 dp=(E[0]@v@E[1]+E[1]@v@E[0])/(2*om[:,None,None])
 dk=-D@(Gam@dp)@D
 kc=np.sum(w[:,None,None]**2*K,axis=0)/M;dc=np.linalg.inv(I+kc);pc=Gam@(dc-PM)
 dkc=np.sum((2*w*wp)[:,None,None]*K+w[:,None,None]**2*dk,axis=0)/M**2
 dpc=Gam@(-dc@dkc@dc)
 return -1j*pc@dpc@(I-pc)
for q in [np.array([.02,0.,0.,0.]),np.array([-pi+.02,0.,0.,0.])]:
 Ba=coarse2_analytic_derivative(q);Bf=Bminus2(q)
 print('exact analytic derivative difference',np.linalg.norm(Ba-Bf),'max',np.max(abs(Ba-Bf)),flush=True)

```

```python

q0=np.zeros(4);H0=PM;Hp=1j*Gam@G[0]/2;B0=(-1j*H0@Hp@(I-H0)).conj().T
print('B0',np.linalg.norm(B0-Bminus2(np.array([1e-4,0.,0.,0.])).conj().T))
p=np.array([pi,0.,0.,0.]);_,_,H=coarse2(p);ls=alias(p)
def block(p):
 _,_,H=coarse2(p);ls=alias(p);R=np.array([R2soft(ell) for ell in ls])
 f=(I-H)@PM@R@PP@Hp;b=-Hp@PM@R.conj().transpose(0,1,3,2)@PP@H
 cov=second_cov(p);Bq=coarse2_analytic_derivative(p)
 W=2*np.einsum('ji,iab,bc,jcd->ad',cov,b.reshape(-1,4,4),Bq,f.reshape(-1,4,4),optimize=True)
 z=np.vdot(B0,W)/np.vdot(B0,B0);err=np.linalg.norm(W-z*B0)
 return z,err
print('soft block',block(p),flush=True)


def fullgrid(N):
 seen=set();S=0j;high=0.;orbits=0
 for p0 in it.product(range(N),repeat=4):
  if p0 in seen:continue
  if not any(p0):seen.add(p0);continue
  orb={tuple((R@np.array(p0))%N) for R,U in rotations()}
  seen.update(orb);p=(2*pi*np.array(p0)/N+pi)%(2*pi)-pi
  z,err=block(p);S+=len(orb)*z;high=max(high,err);orbits+=1
  print('grid progress',N,orbits,len(seen),z,flush=True)
 print('FULL SOFT SECOND',N,'nonzero',S/N**4,'harmonic',-1/N**4,'total',(S-1)/N**4,'orbits',orbits,'max off-proj',high,flush=True)
for N in [2,3,4]:
 fullgrid(N)

```

## 5. Inherited age Cauchy bound in the original weighted ideal norm
The p-sum above evaluates primitive conditional W4 only. To get the full ideal stationary W4 include its inherited four-open transport, not add the primitive of a different generation twice. In the notation of pinned Loop(3),(4) (blob adfd5193f2963937adb8c996f1ea587c3362ee59), use β-rescaled four-slot Wbar and actual scalar ratio β_j/β_{j+r}. Under the admitted large-L fixed cover inequalities, the inherited four-slot block has norm ≤ρ=CL^-2<1, with measured ratios→1 in fixed ages. Let T_i,Q_i be the linear transport/primitive after rescaling and T_*,Q_* their stationary cover limits. Then W_*=Σ_{h≥0}T_*^h Q_* and ||W_n−W_*||≤ρ^n||W_0−W_*||+Σ_{i<n}ρ^{n−1−i}(||Q_i−Q_*||+||T_i−T_*|| ||W_*||). In particular replacing ages h≥K by zero costs at most ρ^K sup_i||Q_i||/(1−ρ). The Ward P3 double contraction is continuous by the uniform exponential first moments of the projector, hence the same tail estimate up to a fixed linear reader norm. This proves an age-tail prescription **for the admitted ideal norm under its pinned stationary supplier**; the floating L3,J6 grids do not verify its numerical constants. The complete physical endpoint still requires W2, finite source placement, primitive axial logarithmic transfer and actual source matching.

## 6. Complete exact-soft first-generation grids
Floating matrix diagnostics, evaluating exact soft-limit formula with proper spatial orbit multiplicities. N=2: nonzero 0.0045661159789091715, total −0.05793388402109083; N=3: 0.003817291513674484, total −0.008528387498671195; N=4: −0.0015812839905911995, total −0.0054875339905911995; N=6: −0.004511894243422389, total −0.005283499181693994; N=8: −0.004730548217401608, total −0.004974688842401608; N=10: −0.0033607118520718646, total −0.0034607118520718644. All imaginary totals at or below 3e−18. The earlier q=.001 direct finite q grid agrees within 1e−8, validating the exact principal residue. The off-axis spin projection per individual momentum need not vanish (max up to .5529); scalar projected orbit sum is linear, so no assertion every block is axial-line proportional. First-generation runnable extension (append to same base helper):
```python

def R1soft(p):
 # lim kappa delta K1(kappa e1,p) for full first-level 81 gauge aliases.
 ell=alias(p);k=np.zeros((1,4));K,D,_,om,Eout=freek(ell);Ei=[PP,PM]
 w=weights(ell);R0=-2j*L*G[0]
 out=np.zeros((n,4,4,4),complex)
 for nu in range(4):
  theta=ell[:,nu]/2
  v=Gam@(np.cos(theta)[:,None,None]*G[nu]-1j*np.sin(theta)[:,None,None]*I)*np.exp(-1j*ell[:,nu,None,None]/2)
  dp=(Eout[0]@v@Ei[1]+Eout[1]@v@Ei[0])/(1+om[:,None,None])
  dK=-D@(Gam@dp)@R0
  ml=pathmom_all(k,ell,nu)[:,0]
  out[:,nu]=(w[:,None,None]*dK+ml[:,None,None]*R0)/L**3
 return out.reshape(-1,4,4)
def R2soft(ell):
 A,K=A1(ell);R=np.einsum('aij,av->vij',R1soft(ell),A)
 w=weights(ell[None])[0];R0=-2j*G[0]
 out=np.empty_like(R)
 for nu in range(4):
  ml=pathmom(np.zeros((1,4)),ell,nu)[0]
  out[nu]=(w*R[nu]+ml*R0)/L**2
 return out
def C2soft(ell):
 p=(L*ell+pi)%(2*pi)-pi
 _,_,H=coarse2(p);R=R2soft(ell);Hp=1j*Gam@G[0]/2
 f=(I-H)@PM@R@PP@Hp
 b=-Hp@PM@R.conj().transpose(0,2,1)@PP@H
 return f,b

def coarse1_analytic_derivative(q,mu=0):
 M=L;k=(q+2*pi*np.array(list(it.product(range(-(M-1)//2,(M+1)//2),repeat=4))))/M
 K,D,_,om,E=freek(k)
 w=np.prod(B(k,M)**4,axis=1)
 wp=4*B(k[:,mu],M)**3*Bprime(k[:,mu],M)*np.prod(B(k[:,[j for j in range(4) if j!=mu]],M)**4,axis=1)
 v=1j*Gam@(np.cos(k[:,mu])[:,None,None]*G[mu]-1j*np.sin(k[:,mu])[:,None,None]*I)
 dp=(E[0]@v@E[1]+E[1]@v@E[0])/(2*om[:,None,None])
 dk=-D@(Gam@dp)@D
 kc=np.sum(w[:,None,None]**2*K,axis=0)/M;dc=np.linalg.inv(I+kc);pc=Gam@(dc-PM)
 dkc=np.sum((2*w*wp)[:,None,None]*K+w[:,None,None]**2*dk,axis=0)/M**2
 dpc=Gam@(-dc@dkc@dc)
 return -1j*pc@dpc@(I-pc)

q0=np.zeros(4);H0=PM;Hp=1j*Gam@G[0]/2;B0=(-1j*H0@Hp@(I-H0)).conj().T
def block(p):
 _,_,H=coarse(p);R=R1soft(p)
 f=(I-H)@PM@R@PP@Hp;b=-Hp@PM@R.conj().transpose(0,2,1)@PP@H
 cov=gaugecov_alt(p);Bq=coarse1_analytic_derivative(p)
 W=2*np.einsum('ji,iab,bc,jcd->ad',cov,b.reshape(-1,4,4),Bq,f.reshape(-1,4,4),optimize=True)
 z=np.vdot(B0,W)/np.vdot(B0,B0);err=np.linalg.norm(W-z*B0)
 return z,err

def fullgrid(N):
 seen=set();S=0j;high=0.;orbits=0
 for p0 in it.product(range(N),repeat=4):
  if p0 in seen:continue
  if not any(p0):seen.add(p0);continue
  orb={tuple((R@np.array(p0))%N) for R,U in rotations()}
  seen.update(orb);p=(2*pi*np.array(p0)/N+pi)%(2*pi)-pi
  z,err=block(p);S+=len(orb)*z;high=max(high,err);orbits+=1

 print('FULL SOFT FIRST',N,'nonzero',S/N**4,'harmonic',-1/N**4,'total',(S-1)/N**4,'orbits',orbits,'max off-proj',high,flush=True)
for N in [2,3,4,6,8,10]:
 fullgrid(N)

```
Second-generation exact-soft grid N=2: nonzero .004430025004622426, total −.058069974995377575; N=3: nonzero .006361239442614644, total −.005984439569731034. These do not demonstrate a convergent numerical stationary limit. N=4 pending at time of this append.

## 7. Low-rank stationary A1 (exact, 9.5× full-block speedup)
Let fine transverse variable x, root longitudinal coefficient u, coarse field B, constraint noise κ||Qx+d′u−B||². Minimizing in u gives u=d′†(B−Qx)/|d′|². Then x= X_T B with X_T=Γ_T A†(κ^-1 I+AΓ_T A†)^−1 and A=P′_T Q. Full fine field x+r u, where Qr=d′, hence A1=X_T+r d′†(I−Q X_T)/|d′|² and Schur coarse precision K1=κ(I−Q A1). No dense 324×324 covariance construction needed; use block-diagonal transverse Γ_T on A† and solve four-dimensional inverse. p=0 harmonic A1=L I in principal alias, zero others, K1=0. This is exactly the minimizer of the same normalized gauge conditional, not an approximation. Direct old covariance formula comparisons max A1 error 4.4e−15 at πe1, 2.185e−13 at .02e1, 2.19e−15 generic; corresponding K1 errors ≤7.29e−14. For complete second soft p=πe1 scalar difference 1.39e−17; full runtime .63s versus 6s on same concurrent environment. Generic proper rotation scalar checks ≤9.49e−16. Code (replace A1 by A1fast after definitions; original A1 retained for independent comparison):
```python

def A1fast(p):
 k=alias(p);q=np.expm1(1j*k);qp=np.expm1(1j*p);ds=np.sum(abs(q)**2,axis=1);Q=gauge_Q(p);l0=idx[(0,0,0,0)]
 if np.vdot(qp,qp).real<1e-14:
  ar=np.zeros((4*n,4),complex);ar[4*l0:4*l0+4]=L*I
  return ar,np.zeros((4,4),complex)
 Gt=(I-q[:,:,None]*q[:,None,:].conj()/ds[:,None,None])/ds[:,None,None]
 dp=np.vdot(qp,qp).real;Pt=I-qp[:,None]*qp[None,:].conj()/dp
 A=Pt@Q
 GA=(Gt@A.conj().T.reshape(n,4,4)).reshape(4*n,4)
 inv=np.linalg.inv(I/kap + A@GA)
 XT=GA@inv
 rr=np.zeros(4*n,complex);rr[4*l0:4*l0+4]=L**2*q[l0]
 ar=XT+rr[:,None]@(qp.conj()[None,:]@(I-Q@XT))/dp
 K=kap*(I-Q@ar)
 return ar,K
for p in [np.zeros(4),np.array([pi,0.,0.,0.]),np.array([.02,0.,0.,0.]),np.array([pi/2,pi/3,.4,-.7])]:
 a,k=A1(p);b,h=A1fast(p);print('fast A1',p,np.max(abs(a-b)),np.max(abs(k-h)),flush=True)

```

For very small p use the equivalent positive Schur representation K1=P′_T(κ^-1 I+AΓ_T A†)^−1P′_T instead of subtracting κ(I−QA1) (write `K=Pt@inv@Pt` in code). This avoids cancellation between two identity-scale terms. Exact because P′_T Q A1=A X_T and coarse longitudinal residual is zero. Independent comparison with dense formula at test points remains ≤7.28e−14; use this for any future small-p numerical certification. The earlier grid finite p≥π/6 aliases did not experience dangerous subtraction.

Fast exact-soft full second-generation N=4: nonzero +0.0026091858324565594, harmonic −0.00390625, total −0.0012970641675434406, imaginary +2.9727581567802075e−18; 39 spatial orbits, max individual off-axis-line residual .185062595. In particular nonzero-mode contribution has opposite sign from first-generation N=4 (−.00158128399059). This is finite grid/generation, not stationary integral sign. N=6 fast run pending.

Complete second N=4 independent dense old covariance total −0.0012970641675434315 versus low-rank −0.0012970641675434406 (difference 9.1e−18). N=6 fast exact-soft completed: nonzero +0.002128868198870471, harmonic −0.0007716049382716049, total +0.0013572632605988663, imag −8.34e−19; 119 proper spatial orbits, max off-axis block residual .832383656. This total changes sign relative to first generation N=6 (−.00528349918). No continuum/stationary sign inferred.

## 8. Improved direct stationary residue contraction test
Define U_s(p)=D_s(p)R_s^stat(p), left amputating the raw soft residue. Analytic locality and exact constant Cartan shift give common finite U_s(0) (the apparent pole R_s~1/ρ is a free propagator pole). In particular in the homogeneous difference of two rows with same tree soft Ward data, δU_s(0)=0. For ||δU||_ρ=sup_{p≠0}||δU(p)||/ρ(p), any fixed same-gauge/free transfer is bounded by

 t_s = sup_{p≠0} L^-2 Σ_{ell∈alias(p)} |w(ell)| ||D_{s+1}(p) D_s(ell)^-1|| ||A_{s+1}(p)_ell|| ρ(ell)/ρ(p).

Matrix norms are spectral (uniform in the four gauge directions with Euclidean operator norm; exact tensor block norm may be stronger). More formally use Hilbert-Schmidt norm on the spin matrices and operator norm on gauge maps, then each Kronecker product is bounded by the displayed factors. Principal p→0 has D ratio L, A ratio L, ρ ratio 1/L, so limit contribution 1/L; high aliases have w→0. This subtracts universal residue and is not the erroneous bare weighted 1/ρ contraction. If t_s≤t<1 uniformly and the affine forcing/gauge/free-map drifts converge in the same weighted norm (difference constant zero, controlled first derivatives near p=0), this proves stationary residue convergence by geometric Duhamel. The resulting bounded full graph C and covariance converge under §3, giving complete W4 primitive integral and inherited tail. It remains to certify uniform t_s<1 including all p and s; no general proof from sample values. First ideal L3 numerical sampled maxima on N=4,6,8,10 respectively .30684917,.34894818,.34862927,.34497445, soft .333333334. This suggests a robust contraction at first step but is neither continuous bound nor stationary limit. Exact test code appended (same base and A1fast positive Schur representation):
```python

def jet_factor(p):
 ls=alias(p);A,_=A1fast(p);_,D1,_=coarse(p);_,D0inv,_,_,_=freek(ls)
 rho=np.linalg.norm(np.expm1(1j*ls),axis=1);rho0=np.linalg.norm(np.expm1(1j*p));w=weights(ls)
 normD=np.linalg.norm(D1@D0inv,ord=2,axis=(-2,-1))
 normA=np.linalg.norm(A.reshape(n,4,4),ord=2,axis=(-2,-1))
 return np.sum(abs(w)*normD*normA*rho/rho0)/L**2
for N in [4,6,8,10]:
 mx=(-1,None);seen=set()
 for p0 in it.product(range(N),repeat=4):
  if p0 in seen or not any(p0):continue
  # authorized frame preserves time, use spatial rotations
  orb={tuple((R@np.array(p0))%N) for R,U in rotations()};seen.update(orb)
  p=(2*pi*np.array(p0)/N+pi)%(2*pi)-pi;v=jet_factor(p)
  if v>mx[0]:mx=(v,p)
 print('jet weighted factor first',N,mx,flush=True)
for p in [np.array([1e-2,0,0,0]),np.array([1e-4]*4)]:
 print('soft factor',p,jet_factor(p),flush=True)

```

### Analytic large-L sufficient contraction, using the exact rooted gauge decomposition
Fix J≥4 and original κ. Assume classical *two-sided* transverse gauge precision c ρ(k)^2 P_T≤K_s(k)≤C ρ(k)^2 P_T and free spin norms ||D_s(k)^-1|| ρ(k)≤C_D, ||D_s(k)||≤C_D ρ(k), uniformly in all generations and sufficiently large fixed L, constants fixed before L. These are the precise classical suppliers to check in November (8.5)–(8.16), Proposition18.2 and Bands(2)–(5). Free spin bounds follow from principal simple pole with nondegenerate slope and bounded high-alias tail plus D normal contractive away zero. Do not infer uniform classical gauge constants merely from per-generation positivity.

For p in fundamental cube, fine aliases ell=(p+2πr)/L, principal r=0. ρ(ell)≥c|r|/L for r≠0 and ρ(ell0)≈ρ(p)/L. Exact normalized Q=F+d′ψ:
F_r=L^-2 diag[L-link factor × smooth J-box powers] satisfies ||F_r||≤C/L × a_r, a_r=∏(1+|r_i|)^−J by sine bounds. The rooted ψ_r obeys ||ψ_r||≤C/L: each U−1 or U−W divided by e^{iell_μ}−1 is a discrete path derivative of length O(L), then L^-2 normalization; all remaining box powers bounded by1. Crucially ψ has no high-alias decay in all axes, so cannot bound prior QΓ_TQ† directly by treating this term as smooth. Instead the exact transverse A=P′_T Q=P′_T F eliminates it.

For p small, A_0 on fine transverse space has smallest singular value ≥c_0/L, since normalized F_0→I/L, fine and coarse gradients have same direction up to O(|p|), and smooth box factor tends 1 uniformly in L at fixed small |p|. With upper K_s bound this gives AΓ_TA†≥c_1 ρ(p)^-2 P'_T. Thus B=(κ^-1+AΓ_TA†)^-1 has transverse norm ≤Cρ(p)^2 near zero, ≤κ elsewhere. Low-rank XT_r=(Γ_T)_r A_r† B consequently satisfies ||XT_0||≤CL (small p: L²ρ^-2 × C/L × Cρ²; away zero: same with fixed lower ρ) and ||XT_r||≤ CL a_r/(1+|r|²) for r≠0. Summation against smooth F and bounded ψ gives ||Q XT||≤C Σ a_r/(1+|r|²)≤C, independent of L and s. In root correction r_vector=L² d_0 at principal alias, ||r_vector||≤CL ρ(p), so ||r_vector d′†(I−QXT)/ρ(p)^2||≤CL. Therefore ||A_{s+1}(p)_r||≤CL uniformly, including p→0 (and harmonic p=0 exact). This recovers the needed Fourier stationary transfer bound without a false smoothing claim for ψ.

Substituting in t_s expression above, spin bounds give ||D_{s+1}(p)D_s(ell)^-1||ρ(ell)/ρ(p)≤C_D². Smooth spin four-box weights |w_r|≤C ∏(1+|r_i|)^−4 give uniformly summable alias series. Thus t_s≤C′/L, strict contraction for admitted L chosen sufficiently large after constants C′ fixed. This is a concrete sufficient proof for direct U weighted residue difference; it does not certify the small numerical L=3 or alter the original admitted choice. To complete stationary induction require the affine term evaluated at a common smooth reference U_ref(p) with U_ref(0)=universal Ward value to converge in the ||·||_ρ norm. This follows if normalized classical K_s, D_s and transfer first derivatives converge in a local analytic norm after removing principal momentum pole; identical constant Ward values and C^1 convergence remove the division by ρ. The original November/Stationary/Bands stationary cover convergence is the candidate supplier, not a conclusion from floating grid values. With these precise hypotheses Duhamel gives stationary U, then bounded primitive graph and W4 integral via §§3,5. No need postulate convergence of an arbitrary full source tensor: one regularized soft residue suffices.

Second numerical jet-factor sampled maxima N4 .2943693466300679, N6 .34588786587109843; soft .333333334077. Same source as previous diagnostics, positive Schur A2 and free width L². Reproducible code appended:
```python

def A2fast(p):
 ls=alias(p);Q=gauge_Q(p);d=np.expm1(1j*ls);dp=np.expm1(1j*p);r2=np.vdot(dp,dp).real
 if r2<1e-14:
  ar=np.zeros((4*n,4),complex);l0=idx[(0,0,0,0)];ar[4*l0:4*l0+4]=L*I
  return ar,np.zeros((4,4),complex)
 rhos=np.sum(abs(d)**2,axis=1);PL=d[:,:,None]*d[:,None,:].conj()/rhos[:,None,None]
 Ks=np.array([A1fast(ell)[1] for ell in ls])
 Gt=np.linalg.solve(Ks+PL,I-PL);Pt=I-dp[:,None]*dp[None,:].conj()/r2;A=Pt@Q
 GA=(Gt@A.conj().T.reshape(n,4,4)).reshape(4*n,4)
 inv=np.linalg.inv(I/kap+A@GA);XT=GA@inv
 r=np.zeros(4*n,complex);l0=idx[(0,0,0,0)];r[4*l0:4*l0+4]=L**2*d[l0]
 ar=XT+r[:,None]@(dp.conj()[None,:]@(I-Q@XT))/r2
 return ar,Pt@inv@Pt
def jet_factor2(p):
 ls=alias(p);A,_=A2fast(p);_,D2,_=coarse2(p);D1inv=np.array([I+coarse(ell)[0] for ell in ls])
 rho=np.linalg.norm(np.expm1(1j*ls),axis=1);rho0=np.linalg.norm(np.expm1(1j*p));w=weights(ls)
 normD=np.linalg.norm(D2@D1inv,ord=2,axis=(-2,-1));normA=np.linalg.norm(A.reshape(n,4,4),ord=2,axis=(-2,-1))
 return np.sum(abs(w)*normD*normA*rho/rho0)/L**2
for N in [4,6]:
 mx=(-1,None);seen=set()
 for p0 in it.product(range(N),repeat=4):
  if p0 in seen or not any(p0):continue
  orb={tuple((R@np.array(p0))%N) for R,U in rotations()};seen.update(orb)
  p=(2*pi*np.array(p0)/N+pi)%(2*pi)-pi;v=jet_factor2(p)
  if v>mx[0]:mx=(v,p)
 print('jet weighted factor second',N,mx,flush=True)
for p in [np.array([1e-2,0,0,0]),np.array([1e-4]*4)]:
 print('soft factor2',p,jet_factor2(p),flush=True)

```

**Gauge representative and analytic regularity.** Alternate quotient A contains P_T and root longitudinal ratios that need not be individually differentiable at p=0. For the exact centered source together with the path endpoint derivative, a fine gauge variation fixing all coarse roots annihilates the coarse source; therefore replacing alternate mean by actual rooted tree-slice mean leaves R_stat unchanged. In a difference of two sources with the same gauge covariance/transport prescription, affine path terms cancel, so the homogeneous residue difference also kills root-fixing gradients. Norm contraction may thus use bounded alternate A while differentiability of the actual affine forcing must be established in the pinned analytic tree-slice chart (or directly for the gauge-invariant combined row). Never differentiate the singular quotient indicators termwise at p=0. This is an explicit required regularity bridge in the sufficient criterion, and exact source Ward/root-gradient tests above validate finite cases only.
