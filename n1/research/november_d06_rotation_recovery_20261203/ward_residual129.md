# R129: true Dirac form control, an order-one summable Ward row and a quadratic coherent Ward mark

D06 **Issue #300** / evidence **PR #303**, original Wilson–Majorana under human operator Renko6626; author native OpenAI Dot Astra; separate AI review requested. No Codex. Input commit `6dae6c35524a11a609d60122d2fede178a893c6c`; unchanged frozen D06 catalog `496b64b7c802cf87e13431a8b22630ea45a352a2`. This is the *fermionic contribution to the original E14 bare Ward vector*, not its gauge piece, the scalar mass, or the mixed reverse kinetic stress nicknamed V. Constants uniform on the indicated strict mass/calendar only. No altered action, transfer, contact or score.

**Inputs.** E14 site (29)–(30) `c0622959cf28b586e86b71bf18abdea4ca146998`; R128 all-field ordered forward/reverse defect `6c1b1f213dc0521c8c80204fb595b68927b40798` §5, derivative regrouping `29fd77e32ebe8035229eb58c143b4c627640834c` §§1–3, review `9b51677f40871fa75e2ebd728cd34b1a6f17f0df`. PR53 undivided signed chessboard `f2f17d338387bba7ef075c905fcffe116fae9151`; positive chord envelope R107 `e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4` (1); R78 signed source-free total-variation comparison `69cec95f49d52927e6a12e564e7cd27e2de68d43` §1; independent source restoration R117 `9aff0a1897561658168b71f0e4b404e18952a2f1` §2 and associated review. R92 local gated Rumin `55194eedbca562472f73a3b4018121023c26d23e` §3, R96 `fe2de8ad9142b770af4af3c92f6054351554e8e0` (1), R101 common-coordinate two-root Green `22de90c822556fdbbd10a4d1c455b3014ed6496c` §§1–2, review `644661d3b73efa4b40d6e5758305c2f457800e25`. R111 actual positive slab `9860c490d9bef8ee1f227e0c0df65e2b463c5a9b` items 1–4 and (1); R127 intrinsic thermal weights `b2632951aa62365ef79267b0f9095ae3464ac8be` §2. Original equal even all-AP spacetime, real positive signed normalization, β=4 log N, per-mass centering (then average of centered readings if desired). With other fixed calendar constants the same estimates require the same source hypotheses. §§1–3 use only the actual protected good and chord/comass bounds, |m|≤b/β. §§4–5 use **only** their intersection with the R96 fixed strict negative interval −b₂/β≤m≤−b₁/β with 0<b₁<b₂ below the protected pole. Not the tuned mass or m=0 extrapolation of R96.

## 1. Uniform actual good-field covariant Dirichlet-form inverse, including its exponential conjugates

D=m+W+K, W=Σ_i (T_i−I)* (T_i−I)/2, K*=-K, T_i the actual four adjoint AP spinor shifts. On the spectral gate A={s_min(D)≥c/β}, ||G||≤Cβ, G=D^-1. Let δ=(b+1)/β, s=m+δ≥1/β and s≤(2b+1)/β. Put L=W+s I>0. For G₊=(D+δI)^-1, L^(1/2)G₊L^(1/2)=(I+L^(-1/2) K L^(-1/2))^-1 has norm at most 1 (real part equals I before inversion). In particular ||L^(1/2)G₊|| and ||G₊L^(1/2)|| are ≤s^-1/2 **on all fields**. On A,
```
 G = G₊ + δG₊² + δ² G₊ G G₊ ,
 ||L^(1/2) G L^(1/2)|| ≤ 1 + δ/s + δ² ||G||/s ≤ C.             (1)
```
No positive bare mass or normal D assumption. In the first identity the same shifted resolvent is used twice; since (D+δ) and D commute the usual telescoping expansion is literal. The bounds on both outer factors, not an assumption [G,W]=0, give (1).

For any real torus function φ with neighboring increments ≤α≤1 in absolute value, D_φ=e^φ D e^-φ=D+E_φ. Bounded Wilson hopping and Schur row/column estimates give ||E_φ||≤C₀α; seams still have unit norm. Therefore ||L^-1/2 E_φ L^-1/2||≤C₀α/s. At α=c₀/β with sufficiently small fixed c₀, Neumann inversion of I + (L^1/2 G L^1/2)(L^-1/2 E_φ L^-1/2) gives
```
 ||L^1/2 G_φ L^1/2|| ≤ 2C,   G_φ=e^φ G e^-φ .                (2)
```
Finite N, no bound on the global diagonal weights needed. Both signs of φ and the adjoint bound have the same constants.

For the injection E_x of the original 12-dimensional spin-color fiber, ||L^-1/2 E_x||≤C uniformly in compact fields, β and the torus. Indeed e^-tW=e^-4t exp((t/2)Σ(T_i+T_i*)); each path contributes a unitary AP transport with the same positive scalar coefficient as a periodic simple random walk. Every diagonal block norm is dominated by the periodic scalar heat return, **not** the scalar AP kernel. Its e^-st integral is
```
 N^-4 Σ_k [s+ Σ_i(1−cos(2πk_i/N))]^-1 ≤ C + (s N⁴)^-1 ≤ C .
```
Use centered k labels: a nonzero max-norm shell r has O(r³) sites and denominator ≥c r²/N²; the zero mode costs 1/(sN⁴). Absorb finite fixed fiber rank throughout. On A, take φ(u)=α d(u,x), with d torus graph distance. From (2) and ||L^-1/2||≤s^-1/2,
```
 ||G(y,x)|| ≤ C e^-αd(y,x);
 Σ_y e^(2αd(y,x)) ||G(y,x)||²_HS ≤ Cβ .                     (3)
```
The first inequality has no prefactor β; the second uses ||G_φ E_x||_HS²≤Cs^-1, not the four-volume sum of the pointwise bound. Same for rows by G* (or φ→−φ), with fixed shifted anchors at bounded distance. These are actual one-body estimates, not a gap of the many-body transfer.

## 2. Which original noncommuting Ward coefficients enter?

Write S_x for any one of the following: the literal entire fermionic E14 V^f_ν(x), its R128 fixed-range fermionic residual R^loc_ν(x), one of its specified divergence currents J^f_{μν}(x), their finitely shifted/conjugated geometrical partners, or a fixed finite linear combination. In the original λ^T C source convention, expand the literal bounded number of hops keeping order and spin, using each shift as its AP scalar sign times adjoint parallel transport. All coefficient blocks are finite fixed-rank and bounded in norm by C χ_x with χ_x the sum of ||I−P|| over a **fixed** roster of plaquettes near x. Products of two chords can be included in this coarse bound since every chord≤2. More precisely every block is a sum of:
* a transported single infinitesimal adjoint insertion, color matrix O_left ad(F_p) O_right (periodic short transports, AP signs stay on spin hops), times a fixed spin matrix and scalar, where F_p=±(P−P^-1)/2 at its actual vertex and ||F_p||≤C||I−P||;
* a remaining block of norm at most a fixed sum of products of **two** such chords.

This classification follows from R128 rather than a first Taylor truncation. The two leaves A,B and their shifted differences are exact signed sums of one transported F_p; conjugating ad(F_p) by an adjoint transport just changes the frame. The R128 forward/reverse W_ν, ∇_ν and DJ bilinears have bounded ordered paths through this insertion. Forward E_p and reverse commutator terms are quadratic in chords by their actual compact SU(2) identities; no argument that their individual adjoint traces vanish. The literal commutator-with-test path telescopes only relocate an anchor or a bounded shift; they do not remove the ad(F_p) or introduce an unmarked term. Same for endpoint averages and reflection projections, transposes merely reverse transports and negate the skew ad(F_p). The spin charge C and its inverse in Wick cancel in the traced coefficient or are bounded fixed spin factors. This also explains directly why the result applies to V^f itself, including all its source endpoints; no EOM substitution or missing coincident derivative.

## 3. Exact original crossed contraction: uniformly summable amount, contacts included

Let µ be the positive R78 representative. On A, denote the one-contraction expectation q_x(U) of S_x by Wick with the **original** covariance G C^-1. Set it to zero outside A. Conditioned two-mark Wick decomposes into q_x q_y plus the two original crossed pairings L_xy(U) on A, with their actual signs/order and coefficients (equivalently the corresponding fixed-source cyclic trace). Set L_xy=0 off A. Formula (3) and the finite ranks imply the on-gate bounds |q_x|≤Cχ_x, |q_x q_y+L_xy|≤Cχ_x χ_y. The normalized two-mark original Berezin coefficient and connected subtraction therefore obey
```
 C^orig_S(x,y) = Cov_µ(q_x,q_y) + E_µ L_xy + sp,               (4)
 |C^orig_S(x,y)| ≤ C β^-1 + sp
```
(and likewise with another Ward-group mark satisfying the same one-chord conditions, or its actual reflected adjoint). To justify (4), first use undivided PR53 comass on the complement of its common native good event Γ⊆A. There is no inverse division in that operation. The gated Wick variables are globally bounded by the fieldwise good estimates and zero extension; normalized signed zero-insertion law vs µ differs by sp in TV, and µ(Γᶜ)=sp. Thus their replacement across Γᶜ costs sp even on saturation or coincident anchors. For the chord moment under µ, R107 true H_σ dominates the normalized absolute signed Pfaffian integrals, and R78 TV transfers every bounded fixed chord product at sp price; in particular ||χ_x||_p≤C_p β^-1/2 for fixed finite p. No Wick factorization across gauge fields. This is a source-restored identity with a uniform additive sp per pair; polynomial volume sums of sp remain sp.

There is a stronger direct-loop estimate. For L(x,y)=E_µ L_xy,
```
 Σ_y e^(c d(x,y)/β) |L(x,y)| ≤ C ,                            (5)
```
for some c>0 and all admitted masses in §1. Proof: the absolute crossed traces are bounded by fixed sums of χ_x χ_y ||G(x+a,y+b)||_HS ||G(y+c',x+d')||_HS for fixed offsets a,b,c',d' (or their transposes); constants are unchanged for a finite stencil roster of different types. Apply twice 2uv≤u²+v², giving terms χ_x² or χ_y² times a squared block in either orientation. For χ_x² terms use the weighted row or column bound (3), then Eχ_x²=O(β^-1). For χ_y² terms, **average over x on the torus first**: the l.h.s. is bounded by the translationally stationary sum of positive majorants, independent of the anchor x. Interchange x,y after averaging, apply (3) at the held y endpoint and use Eχ_y². The offset effect on the weight is bounded, and c≤2c₀. This gives Cβ·β^-1=C. Only the good gated L term is exponentially weighted; an additive undivided sp error is **not** multiplied by exp(cN/β). In particular every full native Fourier direct contribution costs O(1)+sp, and its n-th momentum derivative in the ordinary shortest-displacement trigonometric interpolation costs at most C_n β^n. Analytic contact smoothing alone does not bound the nonlocal conditional covariance.

## 4. True coherent first Wick has two chord orders in L², despite one formal chord

Assume now the common protected interval and same finite calendar of R96/R101. On A set H=γ₅D, H₀=free Wilson on the same actual AP spin torus, E_z the site injection. Use the R101 rooted coordinate gauge V_z and its pulled-back free column F_z=V_z* H₀^-1 E_z in the **same Hilbert space** (root normalized). Let Y_z=HF_z−E_z. Then for all u,z and P_s the original dyadic spectral projections of |H|, identity and imported estimates give
```
 1_A E_u*(H^-1 E_z−F_z) = −1_A Σ_s E_u* P_s H^-1 P_s Y_z,
 ||1_A ||P_s E_u||_HS||_{L³(µ)} ≤ C s ,
 ||1_A ||P_s Y_z||_HS||_{L¹⁵(µ)} ≤ C β^-1/2 s^(1/30).
```
Here and only here s in the sum is the *band lower edge*, not the preceding scalar mass shift. For bands s≤1, ||P_s H^-1||≤s^-1 cancels the first s under same-history Hölder 1/(5/2)=1/3+1/15. The s^(1/30) dyadic series sums to O(1), not log β; only a fixed number of larger bands. Equivariance transfers the endpoint estimate to the common H without matching unrelated root frames. Thus with G₀=D₀^-1,
```
 ||1_A ||G(u,z)−V_z(u)* G₀(u,z)||_HS||_{L^(5/2)(µ)} ≤ Cβ^-1/2 .        (6)
```
The fixed gamma-five factor is on the right and commutes with V_z. This weaker exponent but stronger moment than R101's distance-separated comparison is precisely sufficient for the product below. It bounds the inverse-block error, not conditional source transport or localized thermal momentum.

In each first-Wick trace of a single-adjoint-insertion term from §2 insert (6) with its actual pair of fermion sites u,z. Error in L² ≤C||χ_x||_10 β^-1/2=O(β^-1), since 1/2=1/10+1/(5/2); finite-rank spin factors do not matter. For the free-column comparison, G₀(u,z) is color scalar and bounded on the bounded stencil (R93, same seam). The remaining color trace is ±Tr_ad [ad(F_p) O_loop] with the loop based at the insertion: it consists of the ordered stencil path and the actual short z-rooted coordinate comparison path closing it, conjugated at the root or the insertion as needed. On the fixed stencil and large N the latter joins the endpoints by bounded shortest coordinate segments, including lifts across the chart cut, so the loop is contractible on the gauge torus. (The AP signs are spin-sector scalars, not a gauge center.) A fixed-length grid filling with O(1) plaquettes exists; peeling it gives ||O_loop−I|| bounded by C times a fixed sum χ'_x of actual fundamental chords, by unitary telescoping; no commuting plaquettes. Since Tr_ad ad(F_p)=0 exactly, its L² cost is at most C||χ_x χ'_x||₂=O(β^-1) by Hölder. The quadratic remainder blocks already cost O(β^-1) in L² with the true G by (3) and the fourth chord moments. All finite endpoint pairs and true derivative-current placements are included. Consequently
```
 ||q_x||_{L²(µ)} ≤ Cβ^-1 ;   |Cov_µ(q_x,q_y)| ≤ Cβ^-2 .        (7)
```
This is a genuine bound on the **potentially long** first-Wick contribution, not just a zero derivative at a single flat background. It holds also for a centered field by the variance inequality, and separately for mixed products of two such Ward-fermion marks. The two terms in (4) act very differently: the summable signed direct contraction in (5) could still have a nonzero susceptibility, whereas (7) at arbitrarily distant sites is not a summable real-space bound. In particular |C^orig_S(x,y)|≤Cβ^-2+C exp(−c d(x,y)/β)+sp. Constants can depend on the protected interior mass margins and fixed source, not on N. No smallness of the pure gauge residual follows.

## 5. Intrinsic soft thermal band and what remains

For a fixed real reflected-compatible version S of V^f (or one of the R128 finite projected residual/current groups) take the genuine centered transfer slab and its actual reflected adjoint at the same transverse anchor. With a fixed pad containing both placements, the disjoint reflected reading at integer lag t=ceil(Kβ logβ) is O(β^-2) by (4),(5),(7), taking fixed K sufficiently large. The literal R111 two-arc positive sum for the reflected pair retains the forward squared intrinsic entries of S with weight p_i exp(−t h), p_i=λ_i^N/Z, h=log(λ_i/λ_j)≥0; the reverse arc is nonnegative, equal-eigenvalue sector counted with its own single multiplicity. Fixed pad offsets cost at most exp(O(d₀ h)) on a bounded band for fixed d₀. For nonsymmetric S, use the actual trace with its adjoint slab S* and S: each directed orientation carries its own positive modulus, which can differ between the two arcs. Apply the same bound also to S* if the opposite directed amplitude is desired. Only reflection parity may identify the moduli. Equivalently split into real reflection-compatible parts with the shifted bond convention of R128; do not use an unreflected product as a PSD norm. Integrating the real spatial Fourier profiles with N^-3 counting is precisely the same-anchor value by Parseval. Hence on any fixed 0≤h≤c₁/(β logβ),
```
 N^-3 Σ_p Σ_{i,j in band} p_i |S^intr_{ji}(p)|² ≤ C_{c₁} β^-2 .       (8)
```
The displayed sum uses the unordered larger-eigenvalue forward convention; ties need no duplication, and the bound for both orientations holds by the reflected partners. This is a physical thermal statement for the true unweighted low-energy norm (all transverse p averaged) of the fermionic Ward group. The R128 fixed-local argument supplied O(1) for residuals and O(β) for currents. Here genuinely growing separation excludes direct loops and (7) supplies different large-distance control. Neither β^-2 nor its nonnegative restriction to any subset of p is a W-power estimate for the *DC weighted* R127 K_W middle band: the factors (1−e^-Nh)(1+e^-h)/(1−e^-h), individual physical profile normalization, and coherent angular distribution still matter. The O(1) local gauge gradient sector of the same E14 V is not discarded. No full D06, tuning, D10, G, credit or score change. Next seek an estimate on the **coherent quadratic color response**, specifically its source-weighted angular/phase overlap, rather than spending another bare O(β) per fermion line.

Strict Lean and exact Python finite checks certify the resolvent/summation/trace algebra and actual finite Wilson constructions in their scripts, not the nonperturbative source inputs or the claimed analytic theorem end-to-end.

**Author replay.** `python -I -B verify_ward_residual129.py` passed six immutable input pins, 144 exact noncommuting adjoint/AP heat-return PSD blocks, six rational nonnormal accretive-shift form guards, true 192×192 finite Wilson twice-resolvent and 16 actual rooted-column checks, 64 original E14 site coefficients, 576 single-adjoint traced loop subtractions and 30 weighted Schur budgets. `lake env lean -t0 -DwarningAsError=true WardResidual129.lean` passed seven printed declarations; only standard propext/Classical.choice/Quot.sound as reported, no warnings/placeholders. The separate review may include a sharper lag-averaged version of (8); no reliance on that improvement here.
