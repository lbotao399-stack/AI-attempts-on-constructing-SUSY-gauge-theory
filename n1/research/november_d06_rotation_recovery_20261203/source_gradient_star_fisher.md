# Actual Wilson source gradients, weak fermion force and the local gauge-orbit Fisher form

Issue #300 D06 / PR #303, human Renko6626, original Wilson–Majorana, input `f122de3ea19f22cd5e34aefe38c4cacdad933dcb`. Native Dot root, independent astra_measure and fresh_scope_audit source/analytic lanes, separate exact mathematical review. Use [R82's actual annealed Hessian/force estimate](annealed_force_weak_collar.md) on the same positive compressed signed-law representative. This is a genuine source/force estimate and a structural limitation of deterministic tangent coercivity, not a physical scalar correlation decay theorem. No Codex.

## 1. Actual derivative of every deterministic neutral scalar source profile

The strict negative strip I_N=[−b_2/β,−b_1/β], β=4logN/K, and native all-AP/physical AP comparison are unchanged. μ_r has log weight L=−βE_W+F_r, where F_r is the R78 original compressed quarter trace log of Q=D†D (range r~β²logβ, uncompressed degree d~β³logβ). q_(r,x)=∂_(m_x)F_r, real gauge-invariant scalar. Retain the entire original q source coefficient, not a new physical scalar mark. For deterministic complex site profile h define
```
Q_h=Σ_x h_x(q_(r,x)−E_{μ_r}q_(r,x)),  H=diag(h_x)⊗1_(12).
```
We prove the new actual volume-free Dirichlet-energy bound
```
E_{μ_r} Σ_(e,a) |X_(e,a) Q_h|² ≤ C(β²+β⁴/V)||h||_2²,     (1)
```
uniform on the strip (not just the selected mass), V=N⁴, original left Lie derivatives in T_a=−iσ_a/2 normalization.

On the native common real good event, the R82 log-jet comparison applies also to one link and one local mass direction. Indeed D under a local additive mass perturbation and a group shift has analytic bounded-stencil extension; Q(z)=(γ5D(z)γ5)D(z), small complex tube c/β² preserves the contraction of T=1−Q/B_D². Both derivative Cauchy losses are polynomial. For compression error use the all-real uniform trace-polynomial bound on a small real mass interval that keeps the uniform top spectral bound, and the polynomial Markov inequality for the mass derivative (degree ≤2d with inverse-poly β interval cost). Group direction derivatives are controlled by real finite frequency O(d), as R78. Choose a uniform B_D with slack on that real mass interval. Thus the true log p mixed derivative and compressed derivative differ by O(a^s) for every s at good fields. On all fields, each local derivative of the compressed finite-degree closed words is polynomially bounded, so the simultaneous V² sums of fixed jet errors and rare fields remain superpolynomial. More explicitly, Cauchy–Schwarz in the site coefficient sum converts errors per link to ≤ε_N² V ||h||², then the link count O(V) is absorbed. We use NO unlifted inverse on bad fields and do not differentiate the native tag/mark.

First take h real. On good with original G=D^-1, q_x true log derivative equals ½Re Tr(P_x G). The centered derivatives therefore satisfy
```
X_e Q_h=−½ Re Tr(D_e G H G)+superpoly(h).
```
Each D_e has both row and column support in the two spin-color endpoints of e, bounded op and bounded rank. Hence its trace pairing is bounded by C||P_e G H G P_e||_HS. Squaring and summing e and colors costs a fixed incidence constant (every site touches eight links), giving ≤C||G H G||_HS². Write A=G†G, B=GG†. Then
```
||G H G||_HS² = Tr(H† A H B)
 = Σ_(x,y) conjugate(h_x) h_y Tr(A_xy B_yx).
```
Bounding absolute summands by Frobenius Cauchy and 2uv≤u²+v² trades them for ½(|h_x|²||A_xy||_HS²+|h_y|²||B_yx||_HS²). The analogous bound for complex h follows also by splitting real and imaginary parts (do not commute Re with complex coefficients). The good-field comparison to the same complete translated/rotated positive lift allows use of its bounded lifted G in these positive inequalities. Translation invariance of the complete tag law then gives
```
E ||G H G||_HS² ≤ ||h||_2² V^-1 E Tr[(G†G)²].
```
The actual native singular count is (B3) of subpole_bare_scalar_angles.md, #s≤C(1+Vs²) for s≥c/β. Sum dyadic s between c/β and O(1): number in a shell divided by lower s⁴ gives normalized O(s^-2+1/(Vs⁴)), so the fourth inverse moment is ≤C(β²+β⁴/V). This establishes (1) by the above mixed-jet and signed/lift restoration. On bad use all-field mark polynomial and derivative bounds; for TV comparison use only bounded compressed product/jet functions. The complete translated lift, not one fixed tiling, supplies the diagonal trace average.

As an exact fieldwise identity, for any site color φ let d_U φ(e)=φ_x−Ad(U_e)φ_y. Gauge invariance of Q_h yields Σ_e⟨∇_e Q_h,d_U φ(e)⟩=0. This is the literal covariant divergence of its local link source gradient, including all field dependence. Off flat this is not a flat Hodge constraint: differentiation for a deterministic left array w gives, for any gauge invariant S=F_r or Q_h,
```
Σ_e ⟨d_Uφ(e), X_w∇_e S⟩
 = Σ_e ⟨[w_e,Ad(U_e)φ_y], ∇_e S⟩ .
```
Here X_w∇ is the ordered left derivative of the force components. The right side comes from differentiating the U-dependent covariant gradient. It cannot be deleted as if an ordinary Cartesian Hessian annihilated a fixed linear subspace at nonflat fields. Upper gradient energy (1) and this exact identity do not supply a lower inverse energy / global Poisson estimate.

## 2. Actual weak-coupling vanishing of the fermionic link force

Let B_e be the three-color vector of the actual X_e F_r. On the good set its true value is the original ½Re Tr(G D_e^a) up to superpoly. We strengthen the earlier uniform local price to
```
sup_e (E_{μ_r}|B_e| + E_{μ_r}|B_e|²) ≤ C β^(-1/16).      (2)
```
The norm is invariant under site gauge. This is a weak-coupling rate for the **actual** original compressed log-Pfaffian force, not just its mean (which is zero by gauge invariance).

Read subpole_bare_scalar_angles.md (B2)–(B4): the native frozen lifted G=(D+H_alarm)^-1 has all endpoint blocks uniformly O(1), actual singular count (B3), and locally regularized G_δ=(D_lift†D_lift+δ²)^-1 D_lift† compared with the free massless periodic regularized inverse after an embedded small-box tree gauge/seam sign alignment. B3 yields V^-1||G−G_δ||_1≤C(δ+β/V). For a fixed nearest shift μ, let T_μ^0 be the unitary ordinary site shift (unit seam signs harmless). Diagonal block pinching of (G−G_δ)T_μ^0 gives
```
Σ_x ||(G−G_δ)_(x,x+μ)||_1 ≤ ||G−G_δ||_1,
```
and the other orientation similarly. Hence after complete translation tag averaging, each of the needed endpoint-block mean trace errors is ≤C(δ+β/V), rather than merely an extensive bound. D_e is supported in those endpoint offdiagonal blocks, with norm bounded. The frozen force (do not differentiate H_alarm) is uniformly bounded on every native lifted field by B2.

Use δ=β^-1/16 and local integer radius R_0=ceil(β^5/64) of B4. Both endpoints are within the embedded chart; move the local spin structure seam outside the chart and fix a coordinate tree gauge. That estimate compares each regularized endpoint block to the free one with mean error ≤C δ^-2(R_0⁴/√β+β^-1+exp(−c δ(R_0−1)))=O(β^-1/16); for offdiagonal endpoints the same resolvent identity/inward Green distance works (only a fixed one-site loss in the boundary distance). Meanwhile the difference between the transported derivative matrix D_e^a and its flat derivative costs at most C times the local link chord, mean O(R_0⁴/√β); use the crude free inverse norm δ^-1, so this error is O(β^-1/8). Free regularized inverse blocks are color identities. Each flat D_e^a contains an adjoint Lie generator, which is color traceless, and therefore the flat force pairing is exactly zero, regardless of spin, b.c. or local orientation. The gauge alignment rotates the force vector basis by an orthogonal adjoint matrix at its base and does not change its norm. Combining pinched B3, B4 and the exact zero trace gives the desired mean absolute frozen-force bound. The uniform B2 endpoint norm then yields the same bound for its square. Finally return from the whole tagged native lift to μ_r using the first-order R82 jets on good and all-field polynomial derivatives/rare TV on bad. This proves (2). The original unlifted log force is not read at its zeros.

## 3. Complete oriented-star Fisher form and lack of raw spatial suppression

This identifies exactly what site gauge averaging does and does not buy for R82. At every site x let i range over the eight outward directions ±1,...,±4. For +μ the link variable is U_(x,μ) and the outward derivative is its left group shift; for −μ the outward variable is U_(x−μ,μ)^-1 and its left shift is the right shift U_(x−μ,μ)→U_(x−μ,μ)e^(−t T_a) of the stored incoming link. Denote S_(x,i)^a the corresponding derivative of L and B_(x,i)^a that of F_r. Both shifts have zero Haar divergence. Each force vector at x transforms by Ad(g_x) under the exact periodic site gauge action. Invariance of μ_r under independent g_x implies their expected vectors vanish, and for every x≠y,
```
E S_(x,i)^a S_(y,j)^b=0
```
by averaging g_x; same holds for B and mixed B,S. At fixed x, color pairs are scalar multiples of δ_ab by adjoint rotational invariance. This applies even when the two oriented links at distinct base sites are the two ends of the same underlying stored link. Pointwise gauge Ward:
```
Σ_i S_(x,i)=0,   Σ_i B_(x,i)=0.
```
This corresponds to varying g_x, acting on all eight outward link coordinates simultaneously.

By native absolute curvature bound `full_absolute_curvature_law.md`@548321c0 blob `612162750d7539ff8252e99c5d1d2e3c617729` and R78 all-field TV restoration, E_{μ_r}(1−½Tr U_p)=O(β^-1) for every plaquette for large N. For e_i at fixed x, the diagonal Wilson log Hessian for one color is −β/8 Σ_{6p∋ e_i} Tr U_p: each plaquette acquires T_a²=−I/4 in one occurrence, including inverse occurrences. Two distinct opposite outgoing directions share no plaquette on N>2; mixed Wilson term is zero. Two perpendicular outward directions share exactly one elementary plaquette. Orient it to start along i and return along inverse j. Its same-color mixed trace derivative is −Tr(T_a U_p T_a)=+Tr U_p/4. Multiplication by β/2 in L and the sign from exact score integration by parts therefore give the Wilson part of the same-site color Fisher Gram (diagonal 3β/2+O(1), opposite zero, perpendicular −β/4+O(1)). Off-diagonal colors vanish in the *full expectation* by site gauge symmetry; no assertion of fieldwise orthogonality of color derivatives.

For the fermion part the fixed two-link log Hessian is uniformly O(1) on good by B2: only finitely many endpoint G blocks in the exact trace formula. All-field polynomial jets and rare error give expected O(1). This also holds for the outward right tangents. In distinct links converting incoming right derivatives into left uses bounded adjoint coefficients whose other-link derivative vanishes. For the diagonal derivative in the same right-generator direction the converted left coefficient is constant along its own flow (Ad(exp(−tT_a))T_a=T_a). Alternatively the original endpoint second hop derivative is bounded directly in that flow. Thus no O(logβ) loss for these fixed star entries. The exact identity E[(X_i L)(X_j L)]=−E X_i X_j L holds for each outward divergence-free derivative in order. It yields, in each color block, the uniform star matrix
```
E S_(x,i)^a S_(x,j)^a = (β/4) L_* (i,j) + O(1),
L_* = Laplacian of K_(2,2,2,2), four opposite-direction pairs.     (3)
```
Here L_* has diagonal 6, off −1 for perpendicular pairs, zero for the opposite member. It has eigenvalue 0 on constants; 6 on four pair-antisymmetric modes; 8 on three pair-even modes with total zero. Both full and leading matrices vanish on constant star by exact Ward, and the fixed 8×8 perturbation is bounded.

Consequently for arbitrary deterministic real vector half-link array v_(x,i), define star mean vbar_x=(1/8)Σ_i v_(x,i). Exact orthogonality between sites, color rotational invariance and (3) give
```
(3β/2−C) Σ_(x,i) |v_(x,i)−vbar_x|²
 ≤ E|Σ_(x,i) v_(x,i)·S_(x,i)|²
 ≤ (2β+C) Σ_(x,i) |v_(x,i)−vbar_x|² .                    (4)
```
Similarly (2) and the same exact local Ward give
```
E|Σ_(x,i) v_(x,i)·B_(x,i)|²
 ≤ C β^-1/16 Σ_(x,i) |v_(x,i)−vbar_x|² .                (5)
```
These are volume-uniform sharp local gauge-orbit structure and actual weak fermion-force suppression for deterministic coefficients. They are **not** a spatial gradient or physical damping assertion. For one stored-link axis only, coefficients v_(x,+μ)=v(x) and others zero give actual variance (3β/2+O(1))Σ_x|v(x)|² exactly because of distinct-site orthogonality. Even zero-mean slowly varying Fourier v of fixed color and wavelength N has flat gradient energy O(N^-2)||v||², while its Fisher price is order β||v||². No cutoff-uniform bound by β times that flat gradient follows. Pointwise gauge parameter φ actually gives stored tangent φ_x−Ad(U_e)φ_y, not φ_x−φ_y. Each individual fundamental link marginal is Haar under independent endpoint gauge rotations, so E||d_Uφ||²=8Σ_x|φ_x|² and E||d_Uφ−dφ||²=8Σ_x|φ_x|² (for deterministic φ), independent of small plaquette curvature. Local gauge alignment and field-adapted coefficients are necessary; the deterministic white force observation does not obstruct a gauge-covariant random compensated route.

For the actual R80 guard conditional mean under μ_r with exterior Y, every local site gauge transformation of Y lifts to the active links by Haar change of variables and leaves Q_h invariant. Hence the mean derivative along all held outward directions at a site sums to zero; its vector transforms adjoint at the site. In particular E Cov_B(q_x−Eq_x,S_e^a)=0 identically in a deterministic component by gauge symmetry, strengthening R81's Bessel observation but not controlling the average of its square. At a generic collar site there remain order-one independent gauge-orthogonal star directions, so deleting the local gauge-null combination does not remove the O(b³) collar price. Returning to R82's normalized guarded Fourier source J_g, θ its coverage and M selected covariance bound, for deterministic exterior outward v, the conditional response from the fermionic force alone satisfies
```
E |Cov_I(J_g, B_v)| ≤ C sqrt(θ M) β^-1/32 ||v−vbar||_2
```
where B_v=Σ v·B and v is zero on non-exterior links. This follows by conditional CS then global CS using (5); its actual law remains full μ_r. It isolates a smaller fermionic contribution, but the Wilson force contribution and outer mean covariance remain unbounded at the physical price. Treating this as pure-gauge measure comparison would be invalid.

## 4. Actual native-good raw Hessian obstruction with probability lower bound

This is a restriction of a possible pointwise convexity method, not a new general G. The earlier `unmarked_clean_nonconvexity.md` gives a distinct weak-plaquette noncommuting good-field witness. Here we prove a complement-probability lower bound for raw fundamental link Hessian failure on the *actual* native good event. The native mark is the internal W+λD0†D0 form (PR53 Eq2) in adjoint transports, hence invariant under every independent fine-link center flip. The same holds for the complete compressed F_r. In particular flipping a single fundamental U_e→−U_e does not change D at any mass, its gap, Pf orientation, or good marks; it leaves the ordered force and Hessian of F_r exactly unchanged along left Lie shifts of this link.

Let Γ be the common native good event for a fixed admissible tiling, whose μ_r complement has probability O(exp(−cβ²)): R77–R78 give the pointwise compressed density numerator p_r≤exp(o(1)) p_d≤exp(o(1)) M_native, the native bad comass integral relative to Z is O(exp(−cβ²)), and Z_r/Z=1+superpoly. The weaker R78 TV alone would only give exp(−cβlogβ), so use this pointwise domination. For one fixed link e let c_p=Tr U_p/2 for its six plaquettes. The event A_e={Σ_{p∋e}(1−c_p)≤1} has probability ≥1−C/β by the native absolute curvature expectation transferred to μ_r. Thus μ_r(Γ∩A_e)≥1−O(β^-1). On this event Σ c_p≥5. Flip e's center. At that history all six traces negate and native good remains true. For a unit color basis T_a=−iσ_a/2, the second derivative of the actual *negative* log weight S=β E_W−F_r along e is
```
X_e² S = β/4 Σ_{p∋e} c_p−X_e²F_r ≤ −5β/4+C
```
at the flipped field. On good the latter fermion Hessian is fieldwise O(1) by B2 and the R82 jets. This is a negative actual compact-group geodesic second derivative (link left exponential), even though Dirac good was retained. No gauge quotient or Hessian at a stationary point is asserted. The raw center-flipped history can be rough in the fundamental chart; it is not admissible for a genuine small-field cube just because adjoint data are good.

The exact center flip preserves Haar and changes the positive μ_r density by the ratio exp(−2βΣ c_p)≥exp(−12β). Consequently the measure of *native-good fields with this negative second derivative* is at least
```
(1−O(β^-1)) exp(−12β).                                  (6)
```
In particular it cannot be paid by putting all such fields in the existing native exp(−cβ²) good-complement error. This is a quantitative actual-law restriction, not merely a measure-zero counterexample. On the logarithmic calendar the lower bound is N^-48/K for fixed K, which may nevertheless be small enough for some separate polynomial physical price; no claim that it necessarily obstructs such a treatment.

There is a simple finite-density strengthening. Take a deterministic set I_* of positive links no pair of which shares an elementary plaquette, size ≥cV by greedy bounded-conflict selection (at most 18 other links per link from its six plaquettes). Condition on all adjoint projections and all nonpivot fundamental signs; for fixed measurable representative lifts of adjoint links, the remaining pivot center signs σ_e are independent under the actual μ_r, since no plaquette reads two pivots and the fermion part is exactly center blind. Each sign density is proportional to exp(β σ_e h_e) with h_e sum of the six half-traces using the positive chosen lift at that pivot and held other links. Eligibility |h_e|≥5 is independent of these signs, as is Γ. Every ineligible pivot has incident energy 6−σ_e h_e>1 for either sign, and these plaquette lists are disjoint. The expected total energy ≤CV/β thus makes probability of fewer than cV/2 eligible pivots O(β^-1) by Markov. Conditional probability for any eligible pivot to be negative-sign relative to h_e is 1/(1+exp(2β|h_e|))≥1/(1+exp(12β)); at each such good field its Hessian is ≤−5β/4+C. By conditional independence, union probability under μ_r is at least
```
(1−O(β^-1)) [1−exp(−c V/(1+exp(12β)))] .                (7)
```
In particular if K>12 on the stated logarithmic calendar V=exp(Kβ), this tends to one. This is only for the existence of at least one *raw link* with negative curvature, no implication for a fixed spatial observable, not a statement about the physically chosen K if it is smaller. Since q_r and F_r are center-blind, exact center integration is still a natural option and (6),(7) do not obstruct a center-quotiented curvature bound. R82 already excludes uniform whole-collar density ratio comparison even after active centers are integrated, which is a different sufficient method. The original common-good determinant theorem remains valid.

## 5. Source status and remaining actual target

The QCD donor pinned `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7` SMALL_FIELD_EXTERIOR/Window.lean blob `f6ac4e4d015606729522578e6adaef4412ab4471`, Pilot.gap/extended L146+, and Squares.lean blob `5766aec71279d5102113070650763c831b40884b`, weighed L117+, use actual common chart fluctuation Hessian positivity/weighted charge on an entire real cube. Equations (3)–(7) above show why raw deterministic field Fisher, or merely native Dirac good, cannot replace that pointwise chart premise. One needs actual gauge-quotiented, field-adapted local charts and a quantitative source-weighted regularity/conditional propagation estimate. Neither (1) nor weak force (2) is an inverse-energy estimate. Reference R82's additional donor stress-center all-copy roots are still not supplied.

Live main `1617836c3360bdd26a4ec40f516f9c2bcb6b3332` merged assessment PR #419 (ledger `909d43f687fd74fd9d546efac4c3f8b40ca03c55`) after overlap-only E08 proof #418 `c055ba327f8e361718258da2a2eb31556144ff98`; overlap increases to 54.9 while Wilson unchanged 56.58 and D06 0.5/1. PR #268 `83628961411c146e459690af23026e5b9b6cb555` adds overlap `x3_native_paired_mark_pressure_1912.md` blob `fcca63a81434df888320e77475596d6f5751e368` (same-group chiral quartet pressure, joint bad occupation rates still open), `b02_native_bulk_guard_hole_cancellation_1942.md` blob `8acdc81715b84a9d1b8fbd32831084b51494367c` (normal GW mass-squared monotone interface hole and exact common half-core comparison). Original Wilson D_m^*D_m=D_0^*D_0+2mW+m², not the overlap affine positive m² trajectory; no original scalar supplier. No ledger, G, ownership or route edits.

Next use genuine gauge-aligned **random** field directions and conditional integration with actual source-weighted gradient covariance, not raw determinant good → uniform Hessian or deterministic star Fisher coercivity. The missing guard mean variance O(polyβ b^(-6−η)) or physical angular paired decay, common tuned/full graded hierarchy and D10 remain open.

