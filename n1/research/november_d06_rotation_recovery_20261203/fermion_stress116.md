# R116 — true E14 clock row: temporal EOM, exact curvature force, and finite-polynomial mixed coherent placement

Issue #300 / PR #303 D06, original Wilson–Majorana only, human Renko6626, native Dot research lane (independent review requested), input 105094192ac19019f8bd375a884373e453ed58c5. No Codex. This is a source-specific algebraic supplier, not a claim of full E14, H3, or D06. It removes temporal two-hop kinetic marks in the actual clock-forward fermion row, and eliminates every explicit fermionic curvature transport term of (30) from off-contact covariances in favor of a literal gauge force. For the clock-forward offdiagonal kinetic row the surviving mixed coherent marks are *exactly B-divisible*, hence lie in the actual fixed-degree left/right midpoint class being attacked in the companion R116 transported-pair proof. The diagonal row is reduced exactly to an explicit gauge-independent canonically odd two-sided sandwich (its physical hard estimate remains open); the reverse row is not proved here.

## 1. Native charge EOM, with every actual local contact

Use the original Wilson part (29)–(31) of `covariant_translation_stress_dec09.md` c0622959cf28b586e86b71bf18abdea4ca146998, original actual coherent conversion (2)–(9) of `all_slab_majorana_transfer.md` e43f6139774cd87ca54f764fa8f9705667c8726c, and actual source map (4),(8),(19)–(24) of `source_transfer_theorem.md` 75324f1cb1179284b54652d2eb2dc8f16e2087a5. R111's exact original common-cell stress 4bdf72ddcc85b10cab6873270fa63bec573754a5 and spectral 9860c490d9bef8ee1f227e0c0df65e2b463c5a9b retain the original signed AP measure, holonomy, finite-range raw stress, and the R78 genuine uniform local pointwise stress covariance bound. Work at strictly positive finite original partition with 0<κ<1/6, m>-1, and for the uniform prices the same strict inner logarithmic subpole calendar, N even, β=4 log N, original AP in all possible clocks and sufficiently large spatial/clock periods. No formal pointwise EOM on a held Dirac inverse.

Let Q(J)=λᵀ C J λ/2, D=D_W, with exponent −Q(D). Define charge transpose J^♯=C⁻¹JᵀC; this is an algebraic transpose, not a Hilbert adjoint. D^♯=D, (AB)^♯=B^♯A^♯, (γ_i)^♯=−γ_i, T_i^♯=T_i† with adjoint links real and original seam retained. For any even gauge-covariant finite-stencil matrix A(U), not necessarily charge-skew, use the original finite Berezin change δ_A λ=Aλ, keeping links fixed. Its Jacobian derivative is −Tr A. Consequently
```
  <Q(A^♯ D+D A) O> = <δ_A O> − <(Tr A)O>.             (1)
```
Here O is the unmodified complete Grassmann source polynomial, and δ_A acts on every factor in its original order. This follows before division by the finite Z and is valid when the held Pfaffian vanishes; the transformation changes no link variable. If Tr A is a deterministic scalar, the centered identity has only the explicit contact δ_A O. For a localized A the contact vanishes against disjoint spectators, including the same all-AP padded open-slab argument of R115: disjoint padding is taken before using the positive physical eigenbasis. Thus a charge-symmetrized source with D on the outside can be replaced in every noncontact correlator, not just its average or a smooth-background approximation. No identity of naively squared individually mapped insertions is asserted.

## 2. Exact clock-diagonal replacement at arbitrary smearing (not only p=0)

Fix clock τ, P±=(I±γτ)/2, T=Tτ. Define the original directed temporal hopping H=P⁻T+P⁺T† and pure spatial matrix D_s=D+H. Both are charge-selfadjoint, H is unitary and includes the original seam. Let f be a real periodic scalar smearing of the lower temporal-bond anchors, and barf=τ⁻ f be backward translation of f on the site labels (T† f T = barf; scalar multiplication and seam cancel exactly). Set
```
  H_f=P⁻ f T+P⁺ T† f, B_f=−P⁻ f T+P⁺ T† f=γτ H_f,
  G=P⁻ f+P⁺ barf, G^♯=P⁺ f+P⁻ barf, h=f+barf.
```
Then H_f=G H=H G^♯. The actual smeared kinetic bracket of (30) in the ττ component (curvature term zero identically) is
```
   K_ττ(f)={B_f,(T−T†)/2}/2=(h−H h H)/4.              (2)
```
Indeed expansion of the anticommutator uses the two cross products {fT,T†}={T† f,T}=h, while {H_f,H}=H(G+G^♯)H=HhH. The exact factors 1/4 in (2) follow from the original two halves; the stress itself is Q(K_ττ), not twice Q(K_ττ). No commuting of spatial/temporal transporters, or smooth limit.

Use H=D_s−D. Set A_0=−h D_s+(1/2)h D. Since h is scalar and D_s,D charge-selfadjoint,
```
   HhH−D_s h D_s = A_0^♯ D+D A_0.
```
Tr A_0=−6(4+m) Σ_x h(x), since all hops have zero diagonal trace and there are 12 original Majorana spin-color coordinates per site. Thus (1) proves
```
  <(T^f_ττ(f) − Q((h−D_s h D_s)/4)) O>_c
          = −(1/4)<δ_{A_0} O>.                         (3)
```
Only the actual deterministic constant is subtracted in the centered correlator. For f concentrated at a single lower anchor x, h is the sum of the site projections at x,x+τ. The right-hand reference is precisely the sum at these two adjacent time slices of the single-slice source
```
   Y(x)=Q((P_x−D_s P_x D_s)/4),                      (4)
```
where P_x is the site projector onto all 12 original fields. This removes both actual temporal two-step hops including endpoints, for every separation not in the fixed contact stencil, *without* a small-clock expansion. In the diagonal self Fourier covariance the exact noncontact replacement has the factor |1+exp(iu)|² on the Y self covariance; the difference is a genuine finite-support contact polynomial. At u=π only that contact remains; the general hard nodes in R111 are not Nyquist-only, and Y's mixed site hard bound still needs work. Short-support contact price is polyβ by the original R111 compatible stress bounds, the bounded local single-slice source map in (18),(24), and the triangle inequality (or directly the actual derivative in (3)); contact support size is independent of N. The same conclusion holds for common-cell transverse averaging, which only multiplies by bounded phase polynomials.

## 3. Offdiagonal clock-forward kinetic row (μ=τ, ν=s≠τ)

Keep the same H_f,G, with ∇_s=(T_s−T_s†)/2 pure spatial. Define the pure-slice matrix L=γτ G^♯ ∇_s. Since ∇_s^♯=−∇_s and γτ^♯=−γτ,
```
  {B_f,∇_s}/2=(H L+L^♯ H)/2.
```
Here H_f in the first term is H G^♯ and in the second G H; the spatial hops have not been commuted past H. Its actual original kinetic stress differs from Q(K'_τs(f)), K'_τs(f)=(D_s L+L^♯ D_s)/2, by −Q(L^♯D+D L)/2. Tr L=0 because it has only spatial offsite entries. By (1) this difference has exact normalized correlator −<δ_L O>/2, hence vanishes outside a fixed source contact stencil. This handles the complete forward kinetic mark including both directed spin projectors; the reverse T^f_{sτ} inserts an unspecialized temporal ∇τ and can contain H⁻¹, so no exchange μ↔ν is allowed. The E14 tensor is genuinely unsymmetrized before common-cell averaging.

## 4. Actual curvature transport of (30) is a divergence-free gauge force, all indices

Let e=(x,μ), y=x+μ, ξ_e=F_{νμ}(x)−Ad(U_e)F_{νμ}(y). The actual E14 Eq(6) at both endpoints gives the *same* link-divergence trace, 3/8 [Tr U_{νμ}(x−ν)−Tr U_{νμ}(x)]. The derivative of the explicit Ad(U_e) factor contributes zero by the trace of the adjoint generator contraction; the right derivative at the incoming endpoint is the ordinary transported version of the left link derivative. Thus for the original field-dependent gauge vector X_ξ=Σ_j ξ_e^j X_{e,j},
```
   div_Haar X_ξ=0                                      (5)
```
edgewise, not merely after summing over x. For μ=ν the vector is zero. Haar IBP with all original fermion and gauge weight e^(−βE−Q(D)) gives
```
   <Q(X_ξ D) O> = <X_ξ O> − β <(X_ξ E) O>.
```
Consequently the original *entire* E14 fermionic curvature mark −Q(X_ξ D)/4 can be replaced in all off-contact normalized physical source pairs (and padded open matrix elements) by +β X_ξ E/4, with exact contact −<X_ξ O>/4. This uses (5) and the original action sign; no derivative is taken after gauge fixing or a substituted Wilson kernel. The replacement is a real bounded local pure-gauge polynomial force times curvature difference, including temporal plaquettes in the Wilson force when present. The curvature sector is therefore no longer a genuinely fermionic multi-slab coefficient, but a separate gauge hard supplier is still required for this particular force product unless imported with exact source normalization. In particular the R115 complete Haar bound is not itself that product bound. Contact support is fixed, and original finite source and gauge polynomial bounds give a polyβ price whenever paired with the original compatible roster. Identity (5) is checked on actual finite noncommuting rational SU(2) clovers, as well as the source differentiation algebra.

## 5. Exact B-divisibility in the complete forward kinetic coherent coefficient

On the clock spatial slice use r=2κ, the original coherent ψ,barψ of the immutable one-slab source, and the original B (real symmetric), A (antisymmetric complex), ε (real antisymmetric two-spin tensor, ε²=−I). In temporal spin basis,
```
  r D_s = [ B        −ε A
            −A† ε    B   ],
  Q(K)=barψ K_vv ψ + (ψᵀ ε K_uv ψ + barψ K_vu ε barψᵀ)/2
```
for a charge-selfadjoint K. The second formula follows by u=ε barψᵀ, v=ψ, and retains the full mixed block. The spatial B commutes ε. For the forward offdiagonal mark of §3, L_vv=−barf ∇_s and L^♯_vv=−∇_s f, both pure slice; L has diagonal temporal spin blocks. Therefore the **actual mixed coherent coefficient** of K'_τs is
```
    M=−(B barf ∇_s+∇_s f B)/(2r)=B M_1+M_2 B,
    M_1=−barf ∇_s/(2r),   M_2=−∇_s f/(2r).           (6)
```
No inverse B or expansion in m, β, angular derivatives has entered. All pair coefficients of this K' are also finite gauge-polynomial spatial stencils of fixed degree.

Let C=v F be the original site density (C here is a site density, distinct from the charge matrix in Q), F=L_pair det B Γ(rB⁻¹)L_pair† with L_pair=exp(−cᵀ A c/(2r)). The source-transfer Eq(8) maps the raw ordered mixed source barψ Mψ to
```
    C[barψ Mψ]=−r⁻¹ Σ_ij M_ij c_j C c_i†.           (7)
```
The minus sign is the actual Grassmann reordering. Put P=A/r, u_i=c_i†+Σ_j P_ij c_j, w_i=u_i†. From the pinned Eq(12) and exterior-power representation, L_pair c† L_pair⁻¹=c†+P c; L_pair† commutes c†; Γ(r B⁻¹)c†Γ(r B⁻¹)⁻¹=(r B⁻¹)ᵀ c†. As B is real symmetric, we thus have exact *matrix identities on the entire Fock space*,
```
    Σ_i B_ki C c_i† = r u_k C,
    Σ_j B_kj c_j C = r C w_k.                       (8)
```
These include every fully occupied and empty mode and are not a normal-ordered product of separate source maps. Substituting (6) into (7),(8) gives
```
    C[barψ Mψ] = A_L C + C A_R,
    A_L = −Σ_kj (M_1)_kj c_j u_k,
    A_R = −Σ_ik (M_2)_ik w_k c_i†.                  (9)
```
The arbitrary gauge coefficients in M1,M2 commute the canonical matrices as multiplication functions. Each contracted operator is invariant under the gauge action: the local adjoint matrices transform covariantly and canonical columns transform by the same real color matrices. Each operator has bounded degree (at most two canonical generators), fixed gauge representation degree and fixed spatial support about the source anchor, including the extra nearest sites in A/r. Their coefficients are uniformly bounded on the compact admitted κ strip. Pure ψψ and barψbarψ blocks of the same K' map directly to left and right finite gauge polynomials by literal Eq(8), including their factor r⁻¹/2. Thus the *whole forward-row kinetic mark* after its exact native EOM replacement has a sum of genuine slices of the form A_L C+C A_R. The two times arise through f and barf (bounded Fourier phases). The coefficient f at a fixed anchor and its backward translated contribution can be treated separately, no uniform-time profile restriction.

For the clock-diagonal site Y (4) the coherent coefficients before its overall factor 1/4 are
```
    M_ττ(h)=h−r⁻²(B h B−A† h A),
    P_ττ(h)=−r⁻²(B h A+A h B),
    Pbar_ττ(h)=−r⁻²(A† h B+B h A†).
```
Here h is the site profile used in the single-slice source and P,Pbar are the ψψ and barψbarψ blocks in the preceding Q formula, not the projector P±. This follows by multiplying the displayed blocks of D_s; no commutations of h with B,A made except its spin-scalar ε commutation. The pair blocks and mixed −r⁻² B h B individually lie in class (9), while the mixed residual is M_res(h)=h+r⁻² A† h A. Taken alone this mixed residual has the exact site operator
    dΓ(B^(-1/2) M_res B^(-1/2))−Tr(B⁻¹ M_res) I
by the CAR and the actual Cholesky formula; its scalar and number terms are not zero. But for the **entire original diagonal kinetic site mark** there is a stronger exact cancellation, found by the native author lane after the first draft and independently checked below.

Put h diagonal in the original site and spin-color basis, scalar on spin/color, and use for each mode k:
    d_k=(B c)_k, e_k=(B c†)_k, a_k=(A c)_k, b_k=(A† c†)_k.
All c, c† are the original canonical operators. Using Bᵀ=B, Aᵀ=−A and (A†)ᵀ=−A†, the literal source map of Q(h−D_s h D_s) (BEFORE its overall 1/4 in (4)) is exactly the sum over k of h_k times
    −r⁻¹ c_k C c_k† + r⁻³ [d_k C e_k + a_k C b_k − d_k a_k C − C e_k b_k].
The first three terms here are precisely the mixed coherent block above, including the sign from reordering the A†hA term; the last two are the whole pair and bar-pair blocks, not dropped. From (8) and the actual sign of the conjugated annihilator/creator,
    C e_k = r c_k† C + a_k C,     d_k C = r C c_k − C b_k.
Hence, suppressing k, expand the bracket: d(C e)+a C b−d a C−(C e)b = r d c† C−r c† C b. Since the literal CAR gives d c†=B_kk I−c† d, substitution of d C yields r B_kk C−r² c† C c. Consequently the exact **complete** site matrix is
    C[Q(h−D_s h D_s)] = r⁻² Tr(h B) C
                  − r⁻¹ Σ_k h_k (c_k C c_k†+c_k† C c_k).       (10)
For the actual site h of (4), Tr(hB)=6Σ_x h(x), a deterministic scalar because B has diagonal I (noncollapsed spatial period). It drops after connected centering. Since every bare canonical c commutes with the scalar electric K, (10) maps to the same universal on-site flip sandwich c_k X c_k†+c_k† X c_k in the original midpoint position; restoring the factor 1/4 and the two clock translates in (2)–(4) is mandatory. Thus the complete true diagonal fermionic kinetic row reduces off-contact to this **gauge-independent raw odd canonical sandwich summed invariantly over color**. The source is even as a whole; individual odd c_k need NOT preserve the physical Gauss sector. Intermediate transfers between the factors must remain the original unprojected colored ones, not an inserted physical projector. Neither the R114 gauge-independent *even one-cut* f-sum nor the R116 one-sided transport-site estimate covers a two-sided sandwich. Its hard budget is still unproved. This replaces the apparent general non-B-divisible analytic coefficient debt with a specific simpler actual source, and is not a general E14 hard estimate.

## 6. True coincident contacts for the new B-divisible class

We check that (9) transfers source products, not just first derivatives. Let O_x and O_y be two even combinations of the pair and B-divisible mixed type in §5 with disjoint enlarged spatial supports (include all B and A/r neighbors). In their actual coincident Grassmann product order, first put every annihilation factor on the left and every creation factor on the right, with the original signs of Eq(8). For a left-biased M=B M1 term, sum its B contraction in the creation list next to C and apply (8) to move it across C. For a right-biased M=M2 B term, do the same with its annihilation from the left. The intervening factors from the other mark can be moved past these odd factors with their CAR minus signs and **no contraction** since their enlarged supports are disjoint. This cancellation is exactly the Grassmann normal-order parity of the initial product; for pair terms it is the same original normal ordering. Thus the transformed disjoint same-slice product is
```
    C[O_x O_y]=A_x A_y C+A_x C B_y+A_y C B_x+C B_x B_y,
```
where A_x=A_L, B_x=A_R include the pure pair terms of the literal source. This is an identity of full Fock matrices before the trace, not a guessed multiplication of the dressed source. For overlapping supports the contact defect is local; the actual source product is bounded by the pinned local map (18) and the original thermal trace (24), and each finite ordered comparison product is bounded by local fixed relative Fock moments. These local bounds also apply if the marks have scalar gauge coefficients, whose actual polynomial joint product is used.

In original midpoint placement X=K^(1/2) C K^(1/2), put L_x=K^(1/2) A_x K^(-1/2), R_x=K^(-1/2) B_x K^(1/2), so the genuine first-site insertion is S_x=L_x X+X R_x. The fixed-degree electric relative operators are well-defined on the smooth core; their local thermal L² and product moments follow from the actual finite spin-shift Bessel ratio and local electric moments of R113 magnetic lead 40454a5892db045878ed0ca5d14e2d136bc2d4a9. These moments alone do not prove the hard f-sum for these operators. They preserve Gauss individually and act only on their own fixed spatial supports before projection, so disjoint L/R even operators commute.

Write c_fg(t)=Tr(X^(N−t) f X^t g)/Z, with ordered endpoints c_fg(0)=ν_X(fg), c_fg(N)=ν_X(gf). For separated times 1≤t≤N−1 expanding the exact transfer products gives
```
    C_xy(t)=c_Lx,Ly(t)+c_Rx,Ry(t)+c_Lx,Ry(t+1)+c_Rx,Ly(t−1).
```
At t=0 use the disjoint identity above, obtaining the same formula when the negative endpoint is c_Rx,Ly(N−1), and a fixed-support contact otherwise. Thus at nonzero native clock u the entire actual hard Fourier transform is the sum of the four respective c_hat functions with factors (1,1,e^(iu),e^(−iu)), **plus** e^(iu)ν_X([R_y,L_x]) from the true ordered +1 endpoint, and the compact same-slice collision difference. The endpoint trace is another local commutator, zero for disjoint supports, bounded polyβ for nearby using fixed-degree midpoint local moments; this identity does not assume cross Fourier PSD or Hermitian A_x,B_x. Centering removes only a zero-clock constant. For any real spatial profiles of ℓ² norm one, the contact rows left here and the native EOM contact rows are polyβ by finite support, with the original pointwise bounds above. To bound non-Hermitian c_fg, split both f,g into Hermitian and skew-Hermitian parts and apply the actual R114 mixed paired-arc identity 2d7a5daf86fe543cfc5402acaba997f11c594f40 to each; the local commutator term is kept, not dropped. Conditional on the companion R116 fixed-degree conjugation hard f-sum for the Hermitian parts of L/R, this gives a genuine O(W³ polyβ) normalized transverse lattice L¹ hard-plane estimate for this actual clock-forward kinetic row (both temporal translations). The isolated pair/B-divisible contributions of the diagonal row also have that bound, but the stronger cancellation (10) reduces that entire row instead to a specific unpaid sandwich. This file does not independently prove the companion estimate. Without it (1)–(10) and the literal placement/contact identities are exact unconditional source reductions.

## 7. Scope / remaining debt

This is not a complete hard bound for T^f_{τν}, because its explicit gauge-force product (5) still needs the corresponding gauge-only hard estimate. The reverse offdiagonal T^f_{sτ}, all spatial row multislab clover sources in this clock, and the canonical flip sandwich (10) still require suppliers. In particular one cannot equate T^f_{τs} and T^f_{sτ} in forming true S_{τs}, or replace the E14 covariance by an unrelated kinetic current. The original common normalization, actual complete Haar stress and disjoint displacement contacts remain as in R111–R115, with exact physical angular covariance and noncontact Ward residual still open. No G, score, route, tuned mass, or D10 changes.

Exact finite replay: `FermionStress116.lean` verifies the noncommutative EOM decomposition, clock projector bracket, coherent B-factor pull identities and ordered product bookkeeping at finite algebraic level; `verify_fermion_stress116.py` checks actual AP nonconstant-profile Wilson matrix identities, actual rational SU(2) Haar clover divergence, actual finite Gaussian CAR/B cancellation including both sides and disjoint coincidences, and finite ordered Fourier endpoints. Their scope is finite algebra, not the full analytical source theorem or hard f-sum.

Root native replay: strict Lean 4.36/mathlib `lake env lean -t0 -DwarningAsError=true` exited 0 with 10 declarations (including complete flip bracket), only standard propext/Classical.choice/Quot.sound or fewer; no sorryAx. `python3 -I -B r116_research/verify_fermion_stress116.py` exited 0: 256 exact rational clover, 34 AP Wilson, 41 Gaussian/CAR, 16 disjoint and 6 overlap witnesses, 63 ordered endpoints, 4 complete diagonal flip cancellations. Independent reviewer exact 8 additional six-mode full flip fixtures and separately attributed source review attached.
