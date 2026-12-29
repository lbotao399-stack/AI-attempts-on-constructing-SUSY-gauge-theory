# Stronger actual bare magnetic finite marked ratio: radius κ/n and exponential reduced determinant

Addendum to the exact bare M1 four-plus proof cf0acd64… (independent NP/U13 ACCEPT). Still research-only, finite physical bare positivity, NO uniform-in-depth compensated lower or U1 grade.

## 1. Enlarge the actual microscopic patch without losing exact four modes

Let n be microscopic side, V=n^4, U_ref the actual sampled smooth magnetic connection of Band §1 on the true P cover. The bare M=1 proof gives at U_ref precisely four complex plus zero modes, with opposite and fifth singular values at least c_*/n, and ℓ² paired kernel samples converging to the smooth continuum frame. Fix a sufficiently small constant κ>0 depending on this gap and the chosen two physical profiles. Replace the earlier n^-4 product perturbation by the actual product representative-link chord ball of radius κ/n around U_ref.

The true normalized Wilson stencil has uniform finite row/column sums, hence ||X(U)−X(U_ref)||≤Cκ/n. Both physical bare admitted fields have uniform positive Q_W=X†X gap, since true plaquette chords now O(1/n) (in fact O(n^-2)+4κ/n). Thus ||Q_W(U)−Q_W(U_ref)||≤Cκ/n and the true inverse-square-root resolvent formula on [c,C] gives
    ||Q_W(U)^(-1/2)−Q_W(U_ref)^(-1/2)|| ≤C||Q_W(U)−Q_W(U_ref)||.
Indeed integrate the difference of resolvents against π^-1 t^-1/2 dt, bounding the product inverse norms by (c+t)^-2, an integrable weight. Multiplication by actual bounded X gives
    ||D(U)−D(U_ref)||≤Cκ/n.
This is a true operator bound on the same actual magnetic spin Hilbert space, not a smoothness claim about arbitrary perturbations. Choose κ so Cκ<c_*/4. Singular minmax on opposite chirality and the full space gives a new gap ≥c_*/(2n) on opposite block and fifth singular value. The four old kernel columns have new norm ≤Cκ/n, below this gap. Since the actual bare GW opposite-block pairing is unchanged, all four small plus values are again EXACTLY zero. The physical rank is exactly four complex plus, no need a new index comparison or differentiability of the arbitrary perturbation.

Let E_ref,E_U be their actual orthogonal kernel projections. For v∈E_ref, gap on E_U-perp gives ||(I−E_U)v||≤(2n/c_*)||D_U v||≤C'κ||v||. Equal ranks and the usual finite projection angle imply ||E_U−E_ref||≤Cκ. Explicitly the isometry T=E_U E_ref (E_ref E_U E_ref)^(-1/2) from ran E_ref to ran E_U is within Cκ of identity on ran E_ref, since its Gram differs from identity by O(κ²). Actual paired reality is preserved. For each fixed smooth profile, compressions T† f T on the new kernel differ from old compression by at most Cκ||f||∞. At the reference the two positive quaternionic minimum eigenvalues converge to α_f,α_g>0; choose κ still smaller uniformly so both new compressions have a fixed positive lower. Thus on the entire THICKER κ/n patch the actual complete bare Pair(3) saturation scalar is at least δ_fg>0. Neither graph/pressure nor a uniform continuum approximation for an arbitrary rough perturbation is assumed.

## 2. Actual bare reduced Pfaffian has exponent O(V), not V log n

Even on this thicker patch, in each fixed smooth reference atlas chart all actual links are O(1/n) away from local identity, because reference is smooth and perturbation radius κ/n. The true local Wilson/overlap finite-power comparison and cutoff commutator from bare proof §2 still apply without smoothness of perturbations. For any true column u on the physical finite P Hilbert space and cutoff χ in its local trivialization,
    ||nabla_lat(χu)||₂ ≤ C(||D_U u||₂+n^-1||u||₂).
Choose a fixed finite smooth partition with real χ_i supported in those charts, ∑_i χ_i²=1 pointwise (normalize an ordinary subordinate nonnegative bump family by square root of its summed squares). Sample it on actual vertices. Extend each χ_i u in its true chart by zero into an ordinary periodic lattice box of side at most C_atlas n, with enough margin that its local forward differences have the same norms; this is just a comparison space, not another physical regulator. The direct-sum map u↦(χ_i u) is an exact isometry in counting ℓ² because actual local frames are unitary, and the sum of their ordinary discrete gradient energies is bounded by
    sum_i ||nabla_lat(χ_i u)||₂² ≤ C (||D_U u||₂²+n^-2||u||₂²).

For the true singular spectral subspace E_s of D_U with singular height ≤s, this comparison embeds it isometrically into a subspace of the fixed finite direct sum of free scalar lattice Laplacians (all true spin/color coordinates) with Rayleigh quotient ≤C(s+n^-1)². Its dimension is therefore at most the number of free eigenvalues ≤ that value, by ordinary finite minmax. Each free eigenvalue is ∑_μ 4sin²(p_μ/2) on a periodic comparison mesh, and on centered real momenta it bounds c|p|². Counting integer mesh points in four dimensions, including p=0 and all fixed spin/color/atlas multiplicities, gives
    N_U(s):=dim E_s ≤ C V(s+n^-1)^4                     (1)
for 0≤s≤1 (and a larger fixed constant trivially for larger s). This bound is uniform throughout the actual κ/n product ball. It uses only the admitted local operator comparison and true Rayleigh subspace, not pointwise translation invariance of the physical gauge field or a free global momentum assignment.

On the actual nonzero spectrum the previous gap σ≥c_*/(2n) holds exactly. Hence N_nonzero(s)=0 below that gap and N_nonzero(s)≤C' V s^4 for s≥c_*/(2n), by (1). All original half-overlap singulars satisfy σ≤1. The finite log sum satisfies the exact layer-cake identity
    sum_{σ>0} −log σ = integral_0^1 N_nonzero(s) ds/s
                    ≤ C' V ∫_0^1 s³ ds ≤ C'' V.
Equality ignores finitely many endpoint values of the counting step. Original actual reduced Majorana Pfaffian on the paired complement of four zeros is the positive square root of the determinant magnitude on that complement; the skew charge matrix is unitary there in the actual paired basis, so its singular values are the same nonzero σ. Consequently
    p_red(U) ≥ exp(−C V).                                (2)
This is considerably stronger than the conservative all-directions minimum-singular estimate (c/n)^(6V−2). The bound is on the relative physical bare determinant at the smooth reference patch, not a claim about a typical rough interacting field or its normalized pressure.

## 3. Stronger true bare marked ratio, exact physical normalization, still finite only

On the enlarged κ/n product ball true plaquette chord r_p≤C n^-2+4κ/n. Thus actual sum over 6V squares is ≤C(1+κ² n²). The original peak-normalized Wilson/collar product on this admissible patch is bounded below by exp[−C(β+1)(1+κ² n²)] using the same smooth-near-identity collar bound as bare note §3; no original compensating scalar enters. The actual Haar product volume over true 4V representatives is ≥(c_H κ³ n^-3)^(4V) with c_H=8/(3π³). No deck duplication.

Apply the original Pair(3) positive microscopic complete coefficient on this exact four-mode patch. With physical μ_N from the original fixed-ratio Pair(2) (or literal corresponding actual numerical field coefficient for another schedule, no fabricated λ product), the two bare signs cancel and the source factor is μ_N². Outside the patch the actual complete coefficient has the original nonnegative sign. The same positive raw peak denominator has upper1 as previously proved, so
    Z_P(f,g)/Z_P
      ≥ μ_N² δ_fg exp[−C V−C(β+1)(1+κ² n²)]
                    (c_H κ³ n^(-3))^(4V) >0.              (3)
This is stronger than the n^-4 product-ball lower with gauge cost O(β) for sufficiently fine n at the original asymptotic coupling (β logarithmic): the dominant guaranteed entropy cost is −12V log n, not −(54V−2)log n. Formula (3) is valid at each sufficiently fine physical regulator; compare the two proven lower bounds if a different coupling scaling makes the smaller patch cheaper. No compensating scalar, actual generated stationary/retained caps or physical fit was used to establish this finite bare sign and lower for an unscaled source; the original numerical μ_N is multiplied only if supplied.

The dominant microscopic volume Haar loss and exp(−CV) still prevent a uniform-in-depth fixed physical-period lower. Actual power-law or other sub-Vlogn physical normalization cannot offset it. This does not close U15. It sharpens the concrete obstruction and confirms genuine native four-mode saturation and quantitative finite bare positivity separate from the original interacting compensated terminal argument. No grade.
