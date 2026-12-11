# R145: the true gauge charge gap and a relative form/heat comparison with basic one-forms

D06 **Issue #300 / evidence PR #303**; operator Renko6626, native OpenAI Dot Astra mathematical lane, with distinct native AI review. Original Wilson–Majorana only; input `d2d303c6a2fec476e739babbf374805c341b3406`, frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. Same R134 smooth positive compact representative for bounded physical scalar answers of the original strictly subpole, homogeneous all-AP theory, β=4 log N, a=P/N on the stated fixed-P or joint P~√N schedules. The stochastic Hodge spectrum here is neither the physical transfer spectrum nor a continuum dispersion relation. Start from the previous native R144 referee's unreviewed charge candidate; below the relative bound and actual full horizontal heat comparison use an additional horizontal curvature identity. No Codex and no new grade.

Inputs in the same research scope: R134 `collective134.md` 97ad7d945335f44be0571344c4142ff9559f9e96 §§1–3, `clip_entropy134.md` 910b34a068585baa255d1135b4571d86ac7204f4 §2 (positive density, all-field Hessian); R138 `shell138.md` 6bf754a651082b9ff57b44d850b4f1259549b767 §4 (actual Hodge identity); R141 `hodge141.md` eea11f616385cf6e5717621754a39960232c3547 §1 (true grid anchor); R143 `gauss_ward143.md` 02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4 §§1,4 and `gauss_ward_referee143.md` 2456e04d0dad811cf5acf459d20aa1fb1bcda917 (actual finite penalty, fixed-grid restricted form); R144 `projector_derivative144.md` c099ccfe9e32d06eb41ca86194e72380ab67cfb1 and `weighted_vertical_band144.md` c7207a85f39d795c2b28670874f046c64ea46e1c §§1–3 (rare inverse moments on the band and H¹ domain). Keep R142's real heat clocks, high inverse/source dressing and first retardation `hodge_retardation142.md` daf888b3ba1020593972701fba2d806780c8cb51.

## 1. Invariance is exact, before imposing horizontality

Full M=SU(2)^(4V), V=N⁴, compact smooth positive μ_c. The group G=SU(2)^V acts by U_(xy)↦g_x U_(xy) g_y⁻¹, isometrically for the fixed product bi-invariant metric. Periodic site rotations conjugate the actual AP Wilson operator by its fiberwise adjoint-color unitary; both clipped polynomial trace and Wilson action, hence μ_c, are unchanged. Cotangent pullback commutes with d and weighted adjoint δ. Write X_j for fundamental vector fields from an orthonormal basis of the site Lie algebra (no spatially normalized basis); B* is the site→link tangent map, so X_j=B*e_j. In the U⁻¹dU frame, (B*z)_(xy)=Ad_(U⁻¹) z_x−z_y. It follows directly from both endpoint adjoints that B*B is equivariant, selfadjoint and nonnegative, with ∥B∥ bounded by fixed valence independent of V. Hα=H₁+A B*B is the true full unanchored perturbed weighted Hodge operator, H₁=dδ+δd. Write hα,h₁ for their closed forms and A=β+R²(1+logβ)², R=Cβ²(1+logβ). At finite N the full elliptic Hα has a finite-dimensional smooth spectral subspace Π for energies [0,λ*]. Its G representation is unitary.

Let L_j be Lie differentiation, using the same convention for all degrees. The actions are skew-adjoint and commute with d,δ. On each nontrivial irreducible gauge subspace, C_G=−Σ L_j² has eigenvalue c≥c₀>0, since the irreducibles of a product of SU(2)'s have c equal to a fixed metric factor times Σ s(s+1), s half-integral. Any central kernel only removes representations. Pointwise for degrees p=1,2,
  Σ_j |ι_(X_j)ω|² ≤ p∥B∥² |ω|² .
Indeed the frame sum X_j⊗X_j=B*B≤∥B∥² I and contraction over an orthonormal frame sums to p times exterior squared norm. For a smooth Casimir eigen-one-form y, Cartan's L_j y=dι_j y+ι_j dy gives, taking real parts of the complex L² pairings,
  c∥y∥²=Σ_j Re[⟨ι_j y,L_j δy⟩+⟨ι_j dy,L_j y⟩]
            ≤ C√c ∥y∥ (∥δy∥+∥dy∥).                                  (1)
Here δy,dy have the same Casimir eigenvalue or are zero, because of the commutation; all sums are finite at cutoff. Thus h₁(y)≥c/C ∥y∥². In the invariant Π any nontrivial irreducible would contradict hα≥h₁ if λ* is below that uniform gap. Along either R143 λ*→0 the entire band eventually consists of **exactly G-invariant forms**. This statement is on full M first, then restrict to a true discrete translation character. A single site's rotations need not preserve one such character. Invariant forms need not be horizontal. No conclusion about a neutral gap or the signed physical transfer matrix follows.

## 2. The two-horizontal-slot curvature has a small coefficient

Let d_U=σ_min(B*:site→link), L=BB*, Q project onto vertical link directions, P=1−Q. Off a μ_c-null rank-drop set define z=L⁻¹By, v=Qy=B*z, u=Py=y−v. Integrals and projections below are on this same full field space. On Π, R144 (4),(6)–(8), including the boundary term in layer cake, yield for every fixed p
  ∫_{d_U<c'/√β} d_U^(−p)|y|² ≤ sp ∥y∥².
Here and below sp means for every fixed k a C_k N^(−k), uniformly on the admitted calendars, with different exponents allowed under taking roots or multiplication by polynomial factors. Take c' smaller than R144's good threshold. The intermediate tail is N^(Bp) times its nested bad bound and the arbitrarily deep tail is integrable by its s^(cV) estimate; the unweighted bad probability alone would not suffice. Pointwise singular values give for y∈Π
  ∥v∥ ≤ C√β∥By∥+sp∥y∥,   ∥z∥ ≤ Cβ∥By∥+sp∥y∥.                       (2)
On the exceptional use |By|≤C|y| and d_U^(-2) or d_U^(-4) weighted tails. R144 also gives ∥QΠ∥≤C√(βλ*/A)+sp and P,Q send Π into actual rough H¹. We use only these existing H¹ domain estimates, not a new differentiated inverse moment on ∇y.

All three forms y,u,v are G-invariant by (1) and equivariance, u horizontal and v vertical. Let a basic form mean both horizontal and invariant. δv=0: for any smooth scalar f, average f over G before pairing df against the invariant v. The averaged scalar has horizontal gradient. Consequently δu=δy. Cartan for H¹ basic u gives ι_X du=L_Xu−d(ι_Xu)=0 distributionally and hence a.e.; du has only two-horizontal slots. These distributional identities follow by smooth approximation or directly from the weak Lie derivative under the compact group. They hold likewise for any H¹ basic test w.

For any two-horizontal projection H₂=Λ²P, the exact local identity is
  H₂ dv = H₂ Σ_j z_j d(X_j^♭).                                         (3)
Indeed v=Σ z_j X_j^♭; terms dz_j∧X_j^♭ have zero horizontal-horizontal component. Work first on the open set d_U>0, where y smooth, P,Q,z smooth; its complement is null and global v∈H¹, so its weak derivative is an L² form agreeing a.e. with the calculation there. No assumption about an extension of z or its gradient across a singular field. For arbitrary fixed array z, each one-link component of Σz_j X_j^♭ depends only on that same link U and its endpoint colors z_x,z_y. On left link tangent coordinates v_e,w_e the two-form of this fixed field has coefficient
   ⟨Ad_(U_e⁻¹)z_x+z_y,[v_e,w_e]⟩ ,
with bracket normalization from the chosen metric. Mixed distinct-link entries vanish. To see the sign, differentiate Ad_(U_e⁻¹)z_x along U_e exp(sv_e), obtaining −[v_e,Ad_(U_e⁻¹)z_x]; then subtract the swapped derivative and the pairing of [v_e,w_e] with Ad_(U_e⁻¹)z_x−z_y. Ad-invariant inner product gives the stated sum. Each endpoint appears only fixed valence; therefore the full exterior norm is ≤C|z|, with no V factor. This holds for the pointwise value of z in (3). In particular
  ∥H₂dv∥ ≤ C∥z∥ ≤ Cβ∥By∥+sp∥y∥.                                    (4)
Note (3) is not a statement that all of dv has only these components. Horizontalization of the basis is required on *both* slots.

Let h_b be the restriction of the actual Hodge form to H¹ basic one-forms. On the full or chosen grid-character basic Hilbert space the domain is dense: the regular locus projector is smooth; cut off smoothly away from the rank-drop locus using invariant nonzero maximal-minor sum (here det L), multiply the projector applied to smooth approximants, then compact gauge average and finite translation-character average. Gauge averaging and character selection commute as projections by normalization of G by translations. The discarded set is μ-null and the cutoffs converge to one a.e., which suffices for L² density, not a uniform H¹ density claim across the singular stratum. The form is closed by fixed-cutoff Hodge–rough H¹ equivalence, closed L² constraints, and compactly embeds in L² by Rellich. Denote its genuine nonnegative generator by H_b. It is also the invariant part of the full horizontal Hodge restriction because the full horizontal form commutes with G.

## 3. Relative light-band form error, not just absolute closeness

Normalize y or keep its norm explicitly and write E=hα(y)^(1/2), b=√A ∥By∥ and η=Cβ/√A=o(1). From δu=δy, du=H₂dy−H₂dv and (4), taking the norm of the direct sum (δ, d),
  h_b(u)^(1/2) ≤ h₁(y)^(1/2)+η b+sp∥y∥
                ≤ √(1+η²) E+sp∥y∥ .                                 (5)
Cauchy here uses h₁(y)+b²=E², not two independent allowances at the whole energy E².

A second use of the actual variational equation improves the vertical fraction itself. Since δv=0 and du=H₂du, |h₁(u,v)|≤h_b(u)^(1/2)∥H₂dv∥. Testing y against v gives exactly
   h₁(v)+b² = Re ⟨Hα y,v⟩−Re h₁(u,v).                               (6)
On Π the spectral theorem gives ∥Hα y∥≤√λ* E, Hα y∈Π. The first term is bounded by
  ∥QΠ∥ √λ* E (C√(β/A)b+sp∥y∥) ≤ C (βλ*/A) E b + sp ∥y∥².
We used (2), A polynomial in β, λ*≤1 and E≤∥y∥. For the second term use (4),(5) for ≤Cη E b + sp∥y∥². Since βλ*/A≲η, Young in (6) absorbs b²/2 onto the left. Thus uniformly on Π,
  h₁(v)+A∥By∥² ≤ C β²/A E² + sp∥y∥² ,
  ∥Qy∥ ≤ C β^(3/2)/A E + sp∥y∥,   ∥z∥ ≤ C β²/A E + sp∥y∥.              (7)
R138 weighted Weitzenböck with Ric−Hess logρ≥−Cβ gives
  ∥Qy∥_(rough H¹) ≤ C β/√A E + sp∥y∥.                                (8)
In absorbing β∥v∥² use β²/A=O(1). Since β/√A=O(1/(β(1+logβ)²)), (8) is o(√λ*) at the two polynomial R143 thresholds, not merely an absolute H¹ bound. Neither operator graph norm nor relative accuracy at energies below sp is asserted. By h_b(u)=hα(y)+hα(v)−2 Re⟨Hαy,v⟩, (6),(7) also give a two-sided relative form difference |h_b(u)−hα(y)|≤Cβ² E²/A+sp∥y∥².

As one consequence, for a fixed true grid character or full space, write N_b, N_α for the two spectral counts with multiplicities. Uniformly 0≤λ≤λ* along these calendars,
   N_b(λ) ≤ N_α(λ) ≤ N_b((1+Cβ²/A)λ+sp).                             (9)
For the first inequality use basic trials of zero penalty. For the second inject the λ-low space by P, using (5), the upper bound hα(y)≤λ∥y∥² there, and 1−∥v∥²/∥y∥²≥1−Cβ³ λ/A²−sp by (7). The denominator loss is absorbed since βλ/A≲1. All inequalities are additive-sp as λ↓0; this is not an assertion of exact equality at a finite spectral threshold.

## 4. True untwisted propagation, with a residual measured against all basic tests

For every w∈Dom h_b, the same calculation tests against the *full* basic space, not just the polar-transported image of Π. The penalty pairs to zero and ⟨Hα y,w⟩=⟨P Hα y,w⟩. Hence
  h_b(Py,w)−⟨P Hα y,w⟩ = −⟨H₂dv,dw⟩ ,
  |residual| ≤ [C(β²/A) hα(y)^(1/2)+sp∥y∥] h_b(w)^(1/2).               (10)
Conjugate pairings consistently for complex vectors. In particular the vertical derivative of z does not enter the weak-generator error. This is not a pointwise Hilbert norm bound on H_b Py−PHα y.

The true horizontal heat and original penalized heat on zero-twist low initial data now obey, for t>0,
  ∥(e^(−tH_b)P−P e^(−tHα))Π∥ ≤ Cβ²/A + sp √t.                        (11)
Proof: test against arbitrary basic w, set y_s=e^(−sHα)y and w_s=e^(−(t−s)H_b)w. Differentiate ⟨Py_s,w_s⟩ on 0<s<t. P takes Π into the basic form domain, y_s is differentiable there for each finite N (Π smooth finite-dimensional); w_s is in the operator domain. Its derivative is exactly the left residual in (10). The positive spectral theorem bounds hα(y_s)^(1/2)≤C s^(−1/2)∥y∥ and h_b(w_s)^(1/2)≤C(t−s)^(−1/2)∥w∥. Integrate first on interior intervals, then by strong continuity at both endpoints and these integrable majorants: the first product integral is π, the second factor integrates to 2√t. Thus (11) is uniform up to sp on any fixed polynomial real clocks including the R142 schedules. It compares the actual compressed compact law's stochastic heat at zero twist with the full invariant horizontal heat on low inputs, not with a Pi-compressed arbitrary trial operator. One can add the L² input projection error (7) to compare the corresponding embedded fields. It does not authorize dropping R142 high static terms, replacing twist derivatives of H or Pi, omitting retarded virtual currents, identifying physical and stochastic time, or bounding the surviving neutral shear-minus-shear. The AP matched physical covariance, simultaneous tuned graded trajectory, Spin(4) and D10 remain distinct outstanding inputs; no score change.

Finite evidence: CartanHorizontal145.lean checks the real Rayleigh identity/price, Casimir Cauchy algebra, vertical-test absorption, horizontal residual ordering, energy decomposition, fixed-valence cross frame and Duhamel sign. Native Lean 4.36/mathlib, strict `lake env lean -t0 -DwarningAsError=true <file>`. The Python exact program verifies the actual SU(2) stored-link formula including Lie-bracket sign and horizontal disappearance of differentiated coefficients on a one-site periodic four-loop stencil using exact rational Cayley adjoints; finite Maurer–Cartan/adjoint Casimir and scalar inequalities are also checked. These are finite sanity checks, not a full Lean proof of elliptic group actions, domain density, volume-uniform analytic estimates or D06.
