# R123: exact two-endpoint cancellation, and a contracted square component that survives it

**Scope.** Original Wilson–Majorana D06, Issue #300, PR #303, Renko6626, native Dot GPT-6.2 Astra, not Codex. Input head `46b9bc4d2e951d018f9dce1f5a054ecf4b349d18`; main `30547abd7e244914dc7db866fa854e93794b83bb`; frozen catalog `496b64b7c802cf87e13431a8b22630ea45a352a2`. The exact identities are finite-cutoff identities. Asymptotic statements use the original compatible even all-AP strict negative subpole, real mass, β=4 log N, κ→1/8, centered per mass when relevant. This is about the remaining earlier-ψ / later-barψ outer V of the physical reverse stress; it is not a proof of the unreduced D06 milestone.

We obtain (i) a signed boundary formula for general paired nonbacktracking-word masks and a double endpoint commutator for joint true-spin masks, and (ii) a **lower bound for a fully color-contracted bilinear's coefficient**, after summing all NB continuations of two square prefixes, on the actual original gauge law. These statements do *not* give a lower bound after the remaining Berezin/transfer pairing. In fact the entire original unfiltered V is a local polynomial: the very high components of distinct prefix families necessarily cancel when they are all summed.

**Inputs.** Original all-slab Majorana transfer `e43f6139774cd87ca54f764fa8f9705667c8726c` (4), (9), (11), (13)–(14); coherent source theorem `75324f1cb1179284b54652d2eb2dc8f16e2087a5` (8), (18)–(24); original E14 stencil `c0622959cf28b586e86b71bf18abdea4ca146998` (29)–(31). reverse117 `a48f29d6d76e4d931a4ffdf4d8e7053cc01b362a` §1, literal_tail118 `1d9ccb18d5b4af6cdc54680daa4935c7cf584c08` §1, flip117 `2f262908c32852321d5754cd941755124641bc73` (11), sandwich117 `e91501096e72978cbbaed5c09857360d7c7a5d45` §1, twocut118 `088349c41de0ce0723df2b5333bb0367c78a1885` §3. The exact repeated-square Haar identities are in coherent_square122 `900534c198bfafb30d8cf28175f56c5c73035bd6` §1 and square_spin_review122 `8696a738a2e3fc6fe0b2f18d3067579a562d4219`. The original signed/absolute comparison on the admitted calendar is PR53 `f2f17d338387bba7ef075c905fcffe116fae9151`. No overlap-route hypothesis.

## 1. Retain the complete physical odd mark for each Green leg

Drop only the common nonzero stencil scalar, including the coherent r factors, where r=2κ. At one directed s bond, the two-clock contraction has the fixed spin identity and a signed orthogonal color bridge L (that bond and the actual temporal transports in the chosen frame). Processes below apply to either placement of the hopping coefficient, before multiplying the complete leg pair by that coefficient. Keep the genuine seam. Let B=I−κS be the native spatial spin-scalar, A the native skew pair matrix and C the site density. The two chronological odd factors are precisely
$$
 C^{-1}c C=B^{-1}(r c-A^\dagger c^\dagger),\qquad
 C c^\dagger C^{-1}=B^{-1}(r c^\dagger+A c).
$$
The first follows from the actual identity BcC=rCc−CA†c† and the second from CBc†=rc†C+AcC. Replace the Green matrix by a row matrix M on its respective clock, **in both summands of that same leg**. The original inverse coherent maps take earlier rows (α,δ) to (αB/r, δ+αA†/r) and later rows (α′,δ′) to (α′−δ′A/r,δ′B/r). Thus the literal fields are **exactly** (MB)ψ on the earlier side and (MB)barψ on the later side (transpose the row at the final contraction). There is no charge-conjugate pair term left. This is not a commutation of either M or A through B. Joint filtering is allowed by two-sided linearity before endpoint reconstruction; it must leave the two spin/CAR pieces of a given leg tied. The real spin-scalar and orthogonal color tensors with chronological ψ/bar types are invariant under the actual natural involution (complex conjugation and the same −ε on both spin indices). Alternatively project the complete real quadratic at the end. No Gauss projector is inserted at an odd end. This is an identity of the Grassmann source, hence before all spectator products or contact expectations.

### Word version: two differences, including the true root correction

Set s to the small positive root κ=s/(1+5s²) and c₀=(1+5s²)/(1−s²). The native Green row is c₀ Σ s^{|w|} U_w over all rooted NB words, with their actual signed unitary transports, including all endpoint fibers. An appended edge is either a child or cancels its inverse at the end; this law also holds through the AP seam. For any bounded scalar filter f of a leg define
$$
 ({\cal L}f)(w)= f(w)-{\bf1}_{w\ne\varnothing}(\kappa/s) f(w^-)
                         -\kappa s\sum_{z:\,z^-=w} f(z).
$$
There are five children at a nonempty word and six at the root. In the physical endpoint (MB) the coefficient of U_w, before the corresponding endpoint field, is c₀ s^{|w|} ℒ f(w): its three sources are no last hop, the parent followed by the final hop, and each child followed by its inverse. These are equivalences of the actual ordered nonabelian transport, not abelian path counts. Distinct NB words with the same actual holonomy can be kept separate. Absolute convergence follows from 5s<1. The constant-one filter gives zero off the root, as κ/s+5κs=1, and c₀(1−6κs)=1 at the root. For any bounded joint word mask F(w,v) in the original two Green expansions the fully restored tensor is the sum with coefficients
$$
 c_0^2 s^{|w|+|v|}({\cal L}_1{\cal L}_2F)(w,v).
$$
An interior with constant F on both closed one-step neighborhoods drops out at nonroot pairs; more generally the mixed nonroot difference kills a sum of separate one-variable functions on that rectangle. This formula concerns individual Green **path filters before any isotype projection**, not an unconditional assertion about a combined path/true-spin test.

### Actual isotype version: only endpoint hops through the mixed boundary remain

At fixed finite cutoff, take the full tensor G of the two anchored Green rows before the final stencil L. Work in product-Haar coefficient L² on the two clocks with the finite endpoint fibers retained, not in the physical covariance inner product. Let A₁,A₂ denote right multiplication of each row by its own B; they commute, and A₁A₂G is the pair of identity rows. Let T_F be a bounded scalar multiplier on the joint product Peter–Weyl labels (j,k), one vector of link spins per clock. Suppose F(j,0)=F(0,k)=0. Then
$$
  A_1 A_2 T_F G=[A_1,[A_2,T_F]]G.                     \tag{1}
$$
Indeed A₂G has zero k-label everywhere, A₁G has zero j-label, and A₁A₂G is the constant, so the other three commutator terms annihilate G. Finite-volume B⁻¹ is bounded by (1−6κ)⁻¹. B and the scalar multipliers are bounded; PW arguments are therefore legitimate in L² without an inverse electric on G. At fixed finite volume natural integration against the actual finite absolutely continuous density preserves the equality. This is not a uniform change of norm.

For output (j′,k′) and input (j,k) the multiplier in (1), times the two endpoint B matrices, is exactly
$$
 F(j,k)-F(j',k)-F(j,k')+F(j',k').
$$
It is zero if either label doesn't change. A genuine changing step moves the odd endpoint by **one spatial Wilson hop**, and only that stored link's label can change, by at most one spin unit. Hence all outputs for which the mask is constant in either variable throughout the relevant neighbor rectangle give zero. For cuts on named individual links the surviving endpoint at that clock is incident to the cut link: remote last hops cannot see its label. The subsequent bounded link stencil L multiplies only afterward and adds its fixed offsets. For instance for F=1_{j_e≥J}1_{k_h≥K}, with positive *integer* thresholds for the adjoint Green rows, the output on those two links is exactly confined to j′_e∈{J−1,J}, k′_h∈{K−1,K}; both endpoints are on their designated links. This is before any thermal estimate, with no volume factor and with all interior terms summed. (1) is valid without these particular thresholds, but is **not** the R122 length/shape-dependent mask. It does not estimate the mass of the surviving boundary for a moving full-source cut.

## 2. A conditional domination lemma for the *actual* Wilson gauge marginal

Under the original normalized |Pf| gauge law μ, at any one noncollapsed spatial link g, the conditional law given the other fundamental links satisfies
$$
 {d\mu(g\mid\mathrm{ext})\over dg}\le C(1+\beta)^{3/2}                 \tag{2}
$$
a.e., uniformly in the exterior, size and real mass on the admitted family. Here dg is normalized Haar; for zero conditional normalization the exterior has zero marginal and no conditional law is required. This is a domination by Haar measure, not a conditional lower bound, factorization, or spectral gap.

With exterior fixed, the six Wilson staples give exp(h t(g)), 0≤h≤6β, t(g)=Re tr(Vg)/2 for a unit quaternion V. The rest is |P(g)|. The oriented Pfaffian P is a polynomial of uniformly bounded degree in fundamental real quaternion coordinates: the link enters only through the adjoint hopping bilinears, each using one of the 12 Majorana variables at each of its two distinct endpoints. No more than 12 such factors occur in a Berezin monomial, each at most quadratic in quaternion coordinates, so degree ≤24. Real AP signs do not affect this count, and no division by a Pfaffian is used.

Fix any g. Put ρ=min(1/4,(1+h)^(-1/2)); write nearby quaternions as g times a Cayley quaternion ((1−ρ²|u|²),2ρu)/(1+ρ²|u|²), |u|≤1. Haar has Jacobian ≥cρ³ du here. On a hemisphere of directions (all if the first derivative vanishes), the new half-trace is (t(g)(1−ρ²|u|²)+2ρ b·u)/(1+ρ²|u|²) with b·u≥0, so it is ≥t(g)−2ρ². The scalar Wilson factor is ≥e^(−2) times its value at g. On each such ray u=zω, multiplying P by (1+ρ²z²)^24 leaves a polynomial p(z) of degree ≤48, with p(0)=P(g). Uniformly for every such polynomial,
$$
 |p(0)|\le C_{48}\int_0^1 |p(z)|z^2 dz .
$$
For an explicit existence proof take the degree-48 polynomial whose coefficients solve Σ_j c_j/(i+j+3)=1_{i=0}; the moment matrix is positive definite by integration of the square. Its sup norm bounds the functional on the right. The Cayley denominator to power 24 is ≤(17/16)^24 everywhere used. Integrating over the hemisphere of area 2π thus lower-bounds the normalizer by cρ³ exp(h t(g))|P(g)|, with a universal fixed c>0 even if P is tiny or zero at g. This proves (2). For two distinct links, iterated single-link conditional bounds are available for **separated nonnegative test factors** as below; the physical links themselves may be arbitrarily correlated.

## 3. All-continuation square cylinders and the genuinely contracted color coefficient

Consider a single original directed spatial s-bond x→y, its actual earlier ψ / later barψ placement, and one oriented elementary square in the transverse plane through x (earlier clock) and another in the parallel plane through y (later clock). These are disjoint from the coefficient bond and from the fixed temporal bridge. Use cofinal noncollapsed tori. The two finite prefixes are the squares repeated d times; then allow **every** legal NB continuation on both clocks. This is a subseries of the original literal source, with no auxiliary reduction of the fermion content. A filter consisting of the descendants of one prescribed nonempty prefix p gives precisely
$$
  c_0\kappa s^{|p|-1}
       (U_p\,\psi_{\mathrm{end}\,p}-s U_{p^-}\,\psi_{\mathrm{end}\,p^-})
                                                        \tag{3}
$$
on that clock (barψ on the later clock). This follows by the word formula: only p and p⁻ survive, not the descendants. The two endpoints are distinct sites. In the coefficient of ψ_x,barψ_y, only the first term of each dipole (3) contributes, whereas the other three Grassmann endpoint pairs have an offset transverse site. The reversed s-bond anchored at y,x with transverse squares in its own planes has disjoint ordered endpoint species; the other time placement at fixed anchor clock has a different ordered pair of clocks. The test does not assert cancellation or its absence with all *other* prefix families at the same directed bond. After dividing out (c₀κs^{4d−1})² and the original fixed stencil scalar, for each common spin component the coefficient matrix is
$$
           M(P,Q)=R_d(P)^\mathsf{T} L R_d(Q),
           \qquad R_d(P)=\operatorname{Ad}(P^d).
$$
P,Q are actual fundamental plaquettes at their respective clocks. The result is the single color-contracted, gauge-invariant ordered fermion bilinear, with a signed orthogonal L in the actual frames. We use its Euclidean *coefficient* norm, i.e. the Frobenius norm over the external Grassmann generator labels, which is frame invariant. There is no sum of unrelated operators with physically open color. Pointwise ||M||_F²=3. Summing its two diagonal spin components just doubles both color norms. Endpoint AP signs factor as signed orthogonal matrices and do not affect them.

Let H(P) be the projection of R_d(P) on the two top coefficient spins d−1,d on every edge of this square; define the other H similarly. Because every edge in P is distinct and multiplication or inversion is Haar unitary and preserves isotypes in the other fixed variables, the single-P spin projected function is simultaneously pure at that same spin on each constituent edge. The finite top-top projection of M is exactly H(P)^T L H(Q), since L uses none of those edges. Write N(P)=nn^T with n its unit quaternion axis (irrelevant at Haar-null central elements), and E(P)=R_d(P)−N(P). E(P) is a rotated orthogonal projection onto the transverse plane, so E(P)E(P)^T=I−N(P). The R122 harmonic identity gives
$$
 H(P)=E(P)+D(P),\qquad D=N_{\ge d-1},\qquad
 \int\|D\|_F^2 dg=2/[(d-1)(2d-3)(2d-1)] .
$$
Although H is a finite band, E ranges over all high spins and D need not be a bounded projection uniformly in d. These identities are L² identities, enough by (2). Holding the other links fixed, one selected link is sent to P by translation/inversion. Apply (2) to that link. For fixed d=⌊r₀β⌋, r₀>0, obtain E_μ||D(P)||²≤C_r β^(−3/2), and likewise for Q. Since Q uses a different link and is fixed under the first conditional integral, the expected product of the two squared D norms is ≤C_r β^(−3) by two such applications, not by independence.

Expand HᵀLH−EᵀLE. Its three terms with a D have joint coefficient L²(μ;Frob) norm O_r(β^(−3/4)): use the just proved estimates, orthogonality of L and ||E||_op≤1. For the surviving term there is the **pointwise** identity
$$
 \|E(P)^T L E(Q)\|_F^2
   ={\rm tr}[(I-n_Pn_P^T)L(I-n_Q n_Q^T)L^T]
   =1+(n_P\cdot L n_Q)^2\in[1,2].                       \tag{4}
$$
Thus
$$
 1-O_r(\beta^{-3/4})\le
  \mathbb E_\mu \|H(P)^T L H(Q)\|_F^2
 \le 2+O_r(\beta^{-3/4}) .                              \tag{5}
$$
Equivalently the difference from E_μ[1+(n_P·Ln_Q)²] has that rate. In passing from norms to squares both L² norms are O(1). For the finite projection in (5) we also have the identical bounds under the **original signed normalized gauge expectation**: the total-variation discrepancy from μ is superpolynomial on the specified calendar, whereas H has global sup at most a fixed polynomial in d by the finite central projector kernel (two isotypes per square suffice even on one link). The pointwise right side of (4) is bounded as well. No lower bound is inferred by multiplying inequalities by a signed law directly.

This diagnostic also survives the genuine R118 retained shape S≤.60β for 8r₀ log(1/s∞)<.60, s∞=(4−√11)/5: the complementary unfiltered raw sum costs poly(β)e^(−.60β) by twocut118 §3, including fixed polynomial weights, endpoint B,A and coherent maps. Taking one external coefficient and then its top spins costs at most poly(β), since there are only eight designated links and two spins on each. The normalized dipole coefficient scales as s^{8d} times a bounded prefactor uniformly above and below, so the relative error is exponentially small in β with strict margin. For example r₀=1/50 is within this range and its bare cylinder amplitude decays *more slowly* than e^(−3β/8), since 8r₀ log(1/s∞)<.32. The top-sector coefficient therefore does not itself pay the N^(−3) **squared** hard target by size. It carries true large spin on both clocks even after bounded endpoint shifts. No inference about its subsequent original normalized Wick expectation follows from a Grassmann coefficient norm: the actual contraction with D_W⁻¹, other prefixes, contact rows or the nonlocal spectator can still cancel it. In particular the whole unfiltered mark has NO such top-top coefficient for large d by §1.

**Use and boundary.** One cannot declare high×high color components dead just because the fermionic ends are contracted; (3)–(5) give a counterdiagnostic to that *method*, not a counterexample to D06. Conversely the nondescript unsigned path tail hides exact cancellation: (1) reduces every pure joint spectral mask to its last-hop mixed boundary. Next: choose a spin mask whose interior is covered by a valid J estimate, and bound the *boundary after summation*, preserving literal contacts. No W³ bound for arbitrary hard V, no soft curvature, mass tuning, score, credit or route change.

**Checks.** Native strict Lean 4.36/mathlib, `lake env lean -t0 -DwarningAsError=true Signed123.lean`, 12 finite algebra/Gram inequalities; standard axioms or fewer, no sorry. `python3 -I -B verify_signed123.py` checks two-clock mixed differences, prefix dipoles, the radial moment tester and rational rotation Gram identities. No formalization of the physical integration or asymptotic estimates is claimed.
