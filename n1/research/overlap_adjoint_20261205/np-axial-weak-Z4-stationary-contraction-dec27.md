# Weak four-slot Z1 in the normalized ideal axial mark, signed contraction and finite full Z4 test

Research-only. Companion notes np-axial-W2-wave-fitted-stationary-generator-dec27.md and np-axial-phase-map-direct-P3-ideal-one-step-dec27.md give actual ideal wave/source fixed point, exact phase map, and direct unmasked per-step forcing. This note solves the four-slot mark difference structurally, evaluates the complete first-generation native−phase weak four-slot and its next-transfer T24 read, and isolates the remaining leading shape response. All numerical values small diagnostic L3,J6,κ1 per canonical g² (ad(iσ/2), C_A=2). Donor β^-1 color metric corresponds ×4 in these ideal units. No physical NLO, stationary numerical extrapolation or score claim.

## 1. Exact marked four-slot recurrence and solution by graph derivative ages
Use Loop adfd5193f2963937adb8c996f1ea587c3362ee59 (1)–(4), Running fc25eb5e0e1942bc56f8295f3e91f6762e24fed1 §4, Pole 4aeccfbd196154aa6a6885ee2e334b5fca5e0674 (1),(2), Rectangular 99ccc444c8cc938df7160bc6f07061d8c77ef898 (3),(6)–(8). Use same open F_a with L^-1 child scaling and full signed average as Loop/Running. Denote E(C)=dΓ(C) for a single particle-hole graph with two creation excitations. Before loop normalization, incoming gauge fluctuation derivative C1 and native axial derivative of that graph F1=∂_a C1 give primitive W4=½ E_Z E(C1)^2, marked V4=E_Z E(C1)E(F1). This is exactly the four-slot component of Loop(2) (scalar first derivatives zero by color). W2+F connected has no four-slot output (disconnected product cancels); W4+F connected has one cross pair leaving four slots.

For inherited primitive square W4=½E(C)^2, take input displaced wedge B(t,a)=1+tC+aA, where C,A are both complementary-to-occupied graphs (products vanish, commute as even exterior creation generators), A the actual leading native source graph. Transfer determinant/graph of Rectangular gives at flat
 C′=E_p† C E_h, A′=E_p† A E_h,
 Y_{ta}=−E_p†(C M A + A M C)E_h,
 scalar first derivative λ_t/λ=Tr(M C)=0 by color.
Expanding λ exp(E(Y)) at t²a and subtracting (T W4)(T F) as Loop(1) cancels the scalar times disconnected pair and the graph quadratic times A′. The connected four-slot result is exactly E(C′) E(Y_{ta}). This equals derivative of the two-open transport of C when changing input stationary graph by the leading native source A. Thus by induction the full unmarked inherited W4 age sum has form ½Σ_h E(C_h)^2 with original Wick covariance, and the full marked weak four-slot V4 has representation Σ_h E(C_h)E(∂_a C_h) (the derivative includes native source on current step and on all open-end maps, including marked L^-1 per age). No need assume independent arbitrary source-labelled spin-only tensor cancels. Four-slot source wave/constant normalization introduces no grade2 correction to an already weak four-slot: their compensations are two-slot. All age weights β_j/β_{j+h+1} as in Loop.

Unit phase native parameter is iB_F, F=x_μ. Its four-slot derivative on unmarked W4 is commutator of preserving B_diag with the two creation graphs. On a translational graph kernel C(q+p,q), with gauge p fixed, iQ[F,C]P=−Q∂_{qμ}C P (simultaneous derivative of both spin momenta). Hence unit phase grade2 four-slot mark is Σ_h E(C_h)E(−Q∂ C_h P). Dividing by its direct P3 amplitude changes only leading two-slot mark at this grade. Therefore normalized weak difference Z1,4=V_a,4−V_phase,4 is solved structurally:
 Z1,4=Σ_h E(C_h) E(ΔC_h),     ΔC_h=∂_a C_h+Q∂_{qμ} C_h P,
with each original covariance and age factor retained. This is an explicit stationary derivative-age solution of the zero-read normalized marked recurrence, not an independent primitive approximation. Loop(4) contracts four-open W4 by CL^-2, marked four-open by CL^-3, and connected source joining bounded on smaller rates; Tree source and projector derivative uniform bounds give geometric or polynomial-times-geometric tail. Thus fixed-age convergence produces stationary Z1,4 under original admitted ideal source and stationary row hypotheses. The earlier direct source map regularity note supplies complete projector derivative convergence; native source derivative follows Tree/Running. No global native physical current identification.

For the T24 contraction of each mixed graph E(C)E(ΔC), same determinant expansion or exact Wick signs in (7) give
 T24 E(C)E(ΔC) = Tr(MC)E(ΔC′)+Tr(MΔC)E(C′)−E[E_p†(C M ΔC+ΔC M C)E_h].
The two traces vanish because each graph is linear in one adjoint color and M free color identity. Therefore direct ℓ3(T24 Z1,4) is the signed sum of this last term with original Gaussian covariance and age labels. This is the necessary missing term in the exact stationary normalization constraint m1*+ℓ3(L1* Z0*)+ℓ3(T24* Z1,4*)=0 (previous note §8). It is not in general zero from P3(Z1)=0.

## 2. Exact native first-step centered axial difference
At bare source, Running(8) and Pole(1),(2) give M→M+a N g with N unchanged, g=iγ_μΓ/2. Since MK=N, exact native source derivative at any pure gauge in the analytic domain is
 K_a=−K g K,
not −D^-1 g D^-1 at hard momenta. Unit phase K_a^Ward=−K_p Γ. For full centered D=(1+K)^-1, use ΓD+DΓ=2DΓD. The exact bare centered source difference satisfies
 ΔK=−K g K+K_p Γ=−D^-1 ΔD D^-1,
 ΔD=(1−D)g(1−D)−D_p Γ(1−2D).
This includes the centered contact. D(p)=iγ·p/2+|p|²I/4+O(p³), so ΔD(0)=0 and its linear term cancels since [g,D_lin]=p_μΓ/2. Thus ΔD_0(p)=O(p²) and bare ΔK_0 bounded near zero. Numerical same-frame check ||ΔD(.01e_1)||=2.4999791667e−5, ||ΔD(.001e_1)||=2.4999997916e−7.

Under first smooth transfer S at coarse identity, native parameter a_in=a/L. Exact centered native-vs-phase difference at each fine gauge field:
 Z_{K,c}(A)=L^-1 S(A) ΔK_f(A) S(A)^T + δK_map(A),
 δK_map=(∂^S K_c)Γ (same map sign as previous note). This is not the bare map alone. At coarse q→0 external and nonzero internal coarse p, finer gauge alias ell=(p+2πr)/L has nonzero ell. Bare ΔD first gauge derivative at k_i=0,k_o=ell:
 ΔD_1=−D_1 g−(1−D_o)g D_1−(D_1)_p Γ+2(D_o)_p Γ D_1,
where momentum derivative simultaneous shifts of both external fine spin momenta hold ell fixed; exact local Wilson D_1=ΓδP from two-projector divided difference and anti-Hermitian gauge vertex. This δD1 uses same link phase and real gamma. In residue of ΔK1 one term D_o^-1 D_1 D_i^-1 ΔD_i D_i^-1 is bounded since ΔD_i=O(q²), hence drops after multiplying q. Remaining bare residue
 R_Δ,f = −D_o^-1 ΔD_1 R0 + D_o^-1 ΔD_o D_o^-1 D_1 R0,
 R0=−2iL γ_μ.
Both S1 terms times incoming/outgoing ΔK0 are bounded. Thus coarse Z raw soft residue R_Z=Rm1 + w(ell) R_Δ,f/L⁴ (one additional source L^-1). Rm1 is exact previously derived transport residue. At flat p, Z_K^0=Km0(p)+L^-2 Σw² ΔK_f(k_l). This is actual first leading shape (not just map projection).

For output graph over flat H, N_Z=Q P_- Z_K P_+H, B_Z=H P_- Z_K P_+H, mark graph derivative is N_Z(1+B)^−1−N(1+B)^−1 B_Z(1+B)^−1. First gauge term ΔC1=N_Z1−N_Z0 B1−N1 B_Z0. Let H_p=coarse(p), Hp'=iΓγ_μ/2 at zero, R=unmarked previous soft residue. Forward/back soft:
 C_f=(1−H_p)P_- R P_+Hp', C_b=−Hp' P_- R† P_+H_p.
 B_f=H_p P_- R P_+Hp', N_Z0(p)=(1−H_p)P_- Z_K^0(p)P_+H_p, B_Z0(p)=H_pP_- Z_K^0(p)P_+H_p.
 ΔC_f=(1−H_p)P_- R_Z P_+Hp'−N_Z0(p) B_f,
 ΔC_b=+Hp' P_- R_Z† P_+H_p−C_b B_Z0(p).
Marked full axial K response is Hermitian, stripped color reverse = minus adjoint; hence the plus sign on R_Z†. Terms with soft external Z0 vanish because raw bounded, projector factors supply q. This is complete native-minus-phase gauge graph source derivative, includes actual source normalization graph ratio and transport map. It is not just derivative of free projector.

## 3. Complete first weak Z4 through next unmasked transfer
First ideal generation incoming W,V=0, so all weak Z1,4 is E_Z E(C1)E(ΔC1) defined above. Next free transfer at final q2=0 open ends only principal alias at fine q1=0, both √L. Marked source parameter scales a_out/L, so these factors **cancel** (do not include extra L as in derivative of an *unmarked* transfer map). Internal contraction M diagonal fine alias l at p1 because primitive gaussian covariance pairs opposite gauge momenta. Use p2=L p1 mod2π, X_l=P_- K_f(k_l)P_+, s_l=w_l/√L, X_c=Σ s_l² X_l, B0=X_c†(I+X_c X_c†)^-1. Exact augmented solve from previous note gives
 M_ll=(P_++X_l)[P_++s_l² B0(P_-−X_l)].
At p2=0 high aliases S_l=0, M_ll=(P_++X_l)P_+, principal p1=0 M=PM. Thus p1=0 primitive inherited mixed contraction vanishes exactly (C,ΔC complementary-to-occupied => C PM ΔC=0). Other fine aliases of p2=0 retained, unlike map derivative M' (which is zero there). Complete signed scalar per canonical (g^2):
 +C_A ∑_{i,j} Cov_{ji} proj_{Fa}[C_back,i M_ll ΔC_fwd,j + ΔC_back,i M_ll C_fwd,j],
 original minus two-open sign × adjoint Casimir minus. Full fine first coarse momentum grid N1=L N2. Every gauge mode p1 uses same complete 81-alias covariance (not only diagonal); no additional factors L. Fa=−T native axial read.

Numeric diagnostic (small L3 not admitted). Generic p1=(.2,.3,.4,.5), the two terms each +.41138359, equal in real part from reversal, rotation checks ≤5.70e−12. Independent finite-q derivative computes Z_K1 with full formula −D_o^-1ΔD1D_i^-1 + corrections including ΔD_i and both source transport path terms, then exact graph derivative. For t=.01,.001,.0001 forward and reverse graph difference from analytic soft norm .003378758,.0003381904,.0000338221. ΔD1 momentum derivative implemented symmetric difference 10^-5 on local analytic D1; no claim interval certification. All other terms use exact matrix formulas in floating arithmetic. The bare ΔD linear cancellation analytic as above.

Full complete first-generation weak Z4 read through next transfer:
 N2=2 (N1=6): +.013368923475226224, imag8.22e−15, 119 proper spatial orbits.
 N2=3 (N1=9): +.014612567339153512, imag−1.37e−15, 350 orbits.
 N2=4 (N1=12): +.016858398278649565, imag2.10e−15, 1127 orbits.
The two cross terms sum equally in real part. This positive term opposes negative complete per-step ideal map forcing (N2 2:−.07407, N2 3:−.01587258, N2 4:−.00919687), no exact cancellation at finite generation. Remaining h1 drift and L1Z0 terms are real suppliers, not omitted by fit. No extrapolated stationary sign.

Reproducible code: same base helper, R1soft and map source functions from np-axial-phase-map-direct-P3-ideal-one-step-dec27.md, including Km1 finite gauge derivative checker. Append below.
```python

g=1j*G[0]@Gam/2
def D_and_prime(k):
 K,Di,P,om,E=freek(k);D=PM+Gam@P
 v=1j*Gam@(np.cos(k[:,0])[:,None,None]*G[0]-1j*np.sin(k[:,0])[:,None,None]*I)
 dp=(E[0]@v@E[1]+E[1]@v@E[0])/(2*om[:,None,None])
 return D,Di,Gam@dp
def Ddiff(k):
 D,Di,Dp=D_and_prime(k)
 diff=(I-D)@g@(I-D)-Dp@Gam@(I-2*D)
 return diff,D,Di,Dp
def Dvert(k,ell,nu):
 om,E=spec(k);oo,Eo=spec(k+ell);th=k[:,nu]+ell[:,nu]/2
 v=Gam@(np.cos(th)[:,None,None]*G[nu]-1j*np.sin(th)[:,None,None]*I)*np.exp(-1j*ell[:,nu,None,None]/2)
 dp=(Eo[0]@v@E[1]+Eo[1]@v@E[0])/(om+oo)[:,None,None]
 return Gam@dp
def Zrawsoft(p):
 ell=alias(p);w=weights(ell);R0=-2j*L*G[0];dlt,D,Di,Dp=Ddiff(ell)
 out=np.zeros((n,4,4,4),complex);k=np.zeros_like(ell);h=1e-5
 xp=np.tile(np.array([h,0.,0.,0.]),(n,1))
 for nu in range(4):
  d1=Dvert(k,ell,nu);d1p=(Dvert(k+xp,ell,nu)-Dvert(k-xp,ell,nu))/(2*h)
  dd1=-d1@g-(I-D)@g@d1-d1p@Gam+2*Dp@Gam@d1
  rr=-Di@dd1@R0+Di@dlt@Di@d1@R0
  out[:,nu]=w[:,None,None]*rr/L**4
 return out.reshape(-1,4,4)+Rm1soft(p)
def Zflat(p):
 ks=alias(p);dlt,D,Di,_=Ddiff(ks);w=weights(ks)
 return np.sum(w[:,None,None]**2*(-Di@dlt@Di),axis=0)/L**2+Km0(p)
def Zgraphs(p):
 _,_,H=coarse(p);R=R1soft(p);Z=Zrawsoft(p);Z0=Zflat(p)
 C=(I-H)@PM@R@PP@Hp;Cb=-Hp@PM@R.conj().transpose(0,2,1)@PP@H
 B=H@PM@R@PP@Hp
 Nz=(I-H)@PM@Z0@PP@H;Bz=H@PM@Z0@PP@H
 Zf=(I-H)@PM@Z@PP@Hp-Nz@B
 Zb=Hp@PM@Z.conj().transpose(0,2,1)@PP@H-Cb@Bz
 return C,Cb,Zf,Zb
for q in [np.array([1e-2,0,0,0]),np.array([1e-3,0,0,0])]:
 print('bare difference O(q²)',q,np.linalg.norm(Ddiff(q[None])[0]),flush=True)
for p in [np.array([.2,.3,.4,.5]),np.array([.3,0,0,0]),np.array([pi,0,0,0])]:
 C,Cb,Zf,Zb=Zgraphs(p);print('Zgraph',p,'norms',np.linalg.norm(C),np.linalg.norm(Zf),np.linalg.norm(Zb),flush=True)
from functools import lru_cache
@lru_cache(maxsize=None)
def Mdiag_all(p2k):
 p2=np.array(p2k);ell=alias(p2);X=np.zeros((n,4,4),complex)
 for l,k in enumerate(ell):
  if np.linalg.norm(k)<1e-12:continue
  X[l]=PM@coarse(k)[0]@PP
 if np.linalg.norm(p2)<1e-12:
  ans=(PP+X)@PP;ans[idx[(0,0,0,0)]]=PM
  return ans
 w=weights(ell);ss=w/np.sqrt(L)
 Xc=np.sum(ss[:,None,None]**2*X,axis=0);B0=Xc.conj().T@np.linalg.inv(I+Xc@Xc.conj().T)
 return (PP+X)@(PP+ss[:,None,None]**2*B0@(PM-X))
def Mdiag(p):
 p2=(L*p+pi)%(2*pi)-pi;l=int(np.argmin(np.linalg.norm((alias(p2)-p+pi)%(2*pi)-pi,axis=1)))
 return Mdiag_all(tuple(np.round(p2,12)))[l]
def T24Zblock(p):
 C,Cb,Zf,Zb=Zgraphs(p);M=Mdiag(p);cov=gaugecov_alt(p)
 a=2*np.einsum('ji,iab,bc,jcd->ad',cov,Cb,M,Zf,optimize=True)
 b=2*np.einsum('ji,iab,bc,jcd->ad',cov,Zb,M,C,optimize=True)
 # open ends product L and marked source a/L cancel
 return np.array([np.vdot(Fa,r)/np.vdot(Fa,Fa) for r in [a,b]])
p=np.array([.2,.3,.4,.5]);ans=T24Zblock(p);print('T24Z block',p,ans,flush=True)
for R,U in rotations()[::5]:print('T24Z rot',np.max(abs(T24Zblock(R@p)-ans)),flush=True)
def gridZ(N):
 n1=L*N;seen=set();S=np.zeros(2,complex);nr=0
 for p0 in it.product(range(n1),repeat=4):
  if not any(p0) or p0 in seen:continue
  orb={tuple((R@np.array(p0))%n1) for R,U in rotations()};seen.update(orb);p=(2*pi*np.array(p0)/n1+pi)%(2*pi)-pi
  S+=len(orb)*T24Zblock(p);nr+=1
 print('T24Z GRID',N,n1,S/n1**4,'sum',sum(S)/n1**4,'orbits',nr,flush=True)
for N in [2,3,4]:gridZ(N)

```
Independent finite-q audit:
```python

def Zrawfinite(q,ell,h=1e-5):
 k=alias(q);ko=k[None]+ell[:,None];n1,n2=ko.shape[:2];flat=ko.reshape(-1,4);ki=np.broadcast_to(k,(n1,n2,4)).reshape(-1,4);es=np.broadcast_to(ell[:,None,:],(n1,n2,4)).reshape(-1,4)
 dl,Do,Doi,Dop=Ddiff(flat);di,Di,Dii,Dip=Ddiff(ki)
 Zout=-Doi@dl@Doi;Zin=-Dii@di@Dii
 wi=weights(k);wo=weights(flat).reshape(n1,n2)
 vshift=np.tile([h,0,0,0],(len(flat),1))
 out=np.zeros((n1,4,4,4),complex)
 for nu in range(4):
  d1=Dvert(ki,es,nu);d1p=(Dvert(ki+vshift,es,nu)-Dvert(ki-vshift,es,nu))/(2*h)
  dd1=-d1@g@(I-Di)-(I-Do)@g@d1-d1p@Gam@(I-2*Di)+2*Dop@Gam@d1
  Z1=-Doi@dd1@Dii+Doi@d1@Dii@di@Dii+Doi@dl@Doi@d1@Dii
  ml=pathmom_all(k,ell,nu);mr=-pathmom_var(ko,-ell,nu).conj()
  out[:,nu]=np.sum((wi[None,:]*wo)[:,:,None,None]*Z1.reshape(n1,n2,4,4)+(ml*wi[None,:])[:,:,None,None]*Zin.reshape(n1,n2,4,4)+(mr*wo)[:,:,None,None]*Zout.reshape(n1,n2,4,4),axis=1)/L**4
 return out.reshape(-1,4,4)+Km1(q,ell)
def Zfinite(q,p,ell):
 qo=(q+p+pi)%(2*pi)-pi;_,_,Hi=coarse(q);_,_,Ho=coarse(qo)
 _,K1,_=Crows_fast(q,ell);ZR=Zrawfinite(q,ell)
 N=(I-Ho)@PM@K1@PP@Hi;B=Ho@PM@K1@PP@Hi
 Nz0=(I-Ho)@PM@Zflat(qo)@PP@Ho;Bz0=Hi@PM@Zflat(q)@PP@Hi
 return (I-Ho)@PM@ZR@PP@Hi-Nz0@B-N@Bz0
p=np.array([.2,.3,.4,.5]);ell=alias(p);l=40;C,Cb,Zf,Zb=Zgraphs(p)
for q0 in [.01,.001,.0001]:
 q=np.array([q0,0,0,0]);qo=(q+p+pi)%(2*pi)-pi
 zf=Zfinite(q,p,ell[[l]]);zb=Zfinite(qo,-p,-ell[[l]])
 print('Z finite soft compare',q0,np.linalg.norm(zf-Zf[4*l:4*l+4]),np.linalg.norm(zb-Zb[4*l:4*l+4]),flush=True)

```

## 4. Exact remaining leading-shape response and inherited part
In signed ideal normalization recurrence, α^(1)=h1,j−h1,j+1+m1,j+ℓ3(L1 Z0)+ℓ3(T24 Z1,4) (rescaled with β ratios). Stationary α β→0 via Running(11), so m1*+ℓ3(L1* Z0*)+ℓ3(T24* Z1,4*)=0. The complete weak four-slot solution above is part, not whole. L1 Z0 contains:
(i) derivative of open marked ideal graph of the leading difference Z0 through the **next exact stationary fine Gaussian**, quadratic mean E[Z0_open,ZZ]/2;
(ii) connected inherited unmarked W2/W4 transfer with Z0 by Loop(1);
(iii) wave derivative on Z0. At final zero momentum smooth open ends only principal fine momentum; flat leading difference Z0(0)=0 and W2(0)=0. Therefore wave derivative P3, W2-connected two-slot and external end derivatives all zero; this follows local principal support and translation conservation, not merely Pole zero.
For inherited W4 square, quadratic source derivative changes internal projection M under input displacement B=1+aZ0: M_A'=(1−M) Z0 M (direct derivative of B K A_F). Direct two-slot connected derivative is −E_p† C M_A' C E_h; trace derivatives vanish by color and open end derivatives zero at soft output. For alias l, A_l=Z0(k_l):
 (M_A')_{ll}=A_l M_ll−Σ_m M_lm A_m M_ml,
 M_lm=(P_++X_l)[δ_lm P_++s_l s_m B0(P_-−X_m)].
This is exact linear physical source derivative in the ideal transfer, not map M' derivative from previous note. The corresponding color-stripped scalar is +C_A times C_b M_A' C_f (marked source scale cancels open factors). Numeric code below evaluates this inherited connected term; remaining primitive Hessian (i) requires actual native tree source second derivative, including all path and inverse terms. Its gauge linear stationary response A1 suffices for Wick quadratic mean because any contracted second stationary Lie vector vanishes by color (same Mixed IBP), but all graph and source Hessian terms must still be computed. No inferred cancellation of primitive (i).

```python

from functools import lru_cache
@lru_cache(maxsize=None)
def MA_diag_all(p2k):
 p2=np.array(p2k);ls=alias(p2);X=np.zeros((n,4,4),complex);Z=np.zeros_like(X)
 for l,k in enumerate(ls):
  if np.linalg.norm(k)<1e-12:continue
  K,_,H=coarse(k);X[l]=PM@K@PP;Z[l]=(I-H)@PM@Zflat(k)@PP@H
 If=PP+X;Jf=PM-X
 if np.linalg.norm(p2)<1e-12:
  M=If@PP;M[idx[(0,0,0,0)]]=PM
  return (I-M)@Z@M
 s=weights(ls)/np.sqrt(L);Xc=np.sum(s[:,None,None]**2*X,axis=0);B0=Xc.conj().T@np.linalg.inv(I+Xc@Xc.conj().T)
 M=If@(PP+s[:,None,None]**2*B0@Jf)
 cross=s[:,None,None]**2*(Jf@Z@If)
 CS=np.sum(cross,axis=0)
 return Z@M-M@Z@M-s[:,None,None]**2*If@B0@(CS-cross)@B0@Jf
def MA_diag(p):
 p2=(L*p+pi)%(2*pi)-pi;l=int(np.argmin(np.linalg.norm((alias(p2)-p+pi)%(2*pi)-pi,axis=1)))
 return MA_diag_all(tuple(np.round(p2,12)))[l]
def connZblock(p):
 _,_,H=coarse(p);R=R1soft(p);C=(I-H)@PM@R@PP@Hp;Cb=-Hp@PM@R.conj().transpose(0,2,1)@PP@H
 M=MA_diag(p);cov=gaugecov_alt(p)
 A=2*np.einsum('ji,iab,bc,jcd->ad',cov,Cb,M,C,optimize=True)
 return np.vdot(Fa,A)/np.vdot(Fa,Fa)
p=np.array([.2,.3,.4,.5]);ans=connZblock(p);print('connZ block',p,ans,flush=True)
for R,U in rotations()[::5]:print('connZ rot',abs(connZblock(R@p)-ans),flush=True)
def gridConn(N):
 n1=L*N;seen=set();S=0j;nr=0
 for p0 in it.product(range(n1),repeat=4):
  if not any(p0) or p0 in seen:continue
  orb={tuple((R@np.array(p0))%n1) for R,U in rotations()};seen.update(orb);p=(2*pi*np.array(p0)/n1+pi)%(2*pi)-pi
  S+=len(orb)*connZblock(p);nr+=1
 print('CONNZ GRID',N,n1,S/n1**4,'orbits',nr,flush=True)
for N in [2,3,4]:gridConn(N)

```

Inherited connected L1Z0 term from this exact M_A' implementation: N2=2 (fine6) −.0018022325781302205, N2=3 (fine9) −.0019906749443186823, N2=4 (fine12) −.0032132825056784575, imaginary ≤4.46e−19, generic proper spatial rotation agreement ≤6.53e−16. Generic p1=(.2,.3,.4,.5) −.0371227056949046. This is only inherited connected part of L1 Z0; primitive gauge Hessian remaining. All numbers canonical g² as above.
