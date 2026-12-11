# Optional control: an explicit non-Wilson Gaussian whose fast scalar covariance carries a quartic contact

Companion to `hodge139.md`. This independent solvable example distinguishes a symmetry-allowed contact from a vanishing theorem. Not a counterexample to original Wilson H3: it has four noncompact scalar species, not compact gauge fields, no fermions or signed measure, and its initial linear source is not all-field bounded. The final paragraph upgrades this to a bounded local source on the same noncompact Gaussian law. No physical source redefinition and no native acceptance/route claim.

On the periodic fine four-torus use centered independent real Gaussian scalar species indexed i=1,…,4, with precision in spatial Fourier variables
```
 L_i(k)=ν/t + ω(k)+ω_i(k),  ω_i(k)=2−2 cos k_i,  ω=Σ_i ω_i,   fixed ν>0.
```
The action is strictly positive, real nearest-neighbor and invariant under proper hypercubic permutations and signs acting on coordinates and permuting species by the underlying unsigned permutation. The frozen Hessian has bounded operator norm. Let q_x=(α/2)Σ_i φ_(i,x), i.e. add the linear source Σ v_x q_x to the log weight. The equilibrium overdamped prior H0 has precise first-chaos eigenvalues L_i(k). For normalized Fourier sources, ||d q̂_k||²=α² and Ĉ_q(k)=(α²/4)Σ_i 1/L_i(k)≤α²t/ν. Let t→∞ with at≥1 and a²t→0, e.g. t=a^-1, or the larger selected contact-splitting clocks; set α²=(a²t³)^−1. Then Ĉ_q is bounded, and the Dirichlet moment ≤a. The local source variance is small: on fixed P or the joint calendar the mean of (ν/t+ω)^−1 is O(1+t/V) in four dimensions by summing fine-momentum shells, hence Var(q_x)≤Cα²(1+t/V). There is deliberately no Wilson pointwise mark bound.

The fast covariance K untruncated in the negligible high-heat tail has Fourier density
```
 K̂(k)=(α²t/4) Σ_i J(ν+t[ω(k)+ω_i(k)]),  J(s)=∫₀¹ exp(−ys) dy.
```
This is the exact difference I−e^-tH0 on the linear source. Restoring the stopped high-frequency term as in (2) costs ≤(α²t/ν)e^-tΛ in Fourier, hence o(a²) for tΛ sufficiently large compared with log N. Write k=ap. Since the derivatives of J on [ν,∞) through third order are bounded, its degree-two Taylor remainder about ν is uniformly ≤C(t a² |p|²)^3. With 0≤ω_i(ap)≤a²p_i² and |ω_i(ap)−a²p_i²|≤C a⁴p_i⁴, direct expansion for all first-zone p gives
```
 a^-2 K̂(ap) = A0 + A2 |p|²
      + (J''(ν)/8) Σ_i (|p|² + p_i²)^2
      + O_ν( t^-1 |p|⁴ + [a² + a²t]|p|⁶ ),
 A0=a^-2 α²t J(ν),  A2=(5/4)α²t² J'(ν).
```
Indeed the order-two Taylor term has coefficient α²t³a²/8=1/8. The error in the order-one lattice dispersion costs O(α²t² a² |p|⁴)=O(|p|⁴/t), also paid. The quartic is 6|p|⁴+Σ_i p_i⁴; hence its anisotropic H4 coefficient is J''(ν)/8>0, since J''=∫₀¹ y² exp(−ν y)dy. This statement concerns a quartic coefficient after the complete physical a^-2, not a new long-range covariance.

For example fix physical P and one smooth compact relative test with nonzero quartic angular jet, strictly inside its torus guard. Sums against its smooth Fourier transform are absolutely summable with every polynomial weight. Constant, radial quadratic and radial quartic symbols give its value, Laplacian and squared Laplacian at zero, all zero for the proper-cube angular difference. Extending first-zone to all modes or removing smooth-test aliases costs arbitrarily high powers of a: A0,A2 and exact multipliers grow at most polynomially in a^-1. The displayed remainder then tends to zero. The surviving distribution is (J''(ν)/8)Σ_i ∂ᵢ⁴δ acting on the physical test, equivalently its H4 differential since squared Laplacian contributes zero. Such tests exist: start with x1⁴ times a small radial bump equal to one at the origin and choose a proper rotation mixing the first two axes by π/4; their values of Σ_i∂ᵢ⁴ at zero differ. This explicit positive, local, rotation-breaking model thus actually produces a fast contact even with vanishing source Dirichlet energy and bounded spatial susceptibility. It imposes no sign or lower bound on κ in the original Wilson measure.

**Bounded-mark strengthening (same Gaussian hidden law).** Replace the source by b_x=(1/2)Σ_i sin(α φ_(i,x)), the derivative of the log weight under a real additive profile coupled to exactly this bounded function. Globally |b_x|≤2 and ||d b̂_k||²≤α² pointwise. Each same-species one-site variance σ² is species-independent by symmetry and uniformly O(1) as above. The orthogonal first Gaussian chaos projection of b is e^(−α²σ²/2) q: Gaussian integration by parts gives Cov(sin(αφ_x),φ_y)=α e^(−α²σ²/2) C_i(x−y) for the component Green kernel C_i. This first-chaos sector and its orthogonal complement are reducing for the Gaussian reversible Langevin generator and translations (the generator maps linear coordinates to their linear drift, and is selfadjoint). The first-chaos contribution to its fast angular functional therefore has the same nonzero limit as q, since α²σ²→0.

For the higher-chaos very small remainder, the exact two-point centered covariance in each species, after subtracting that first chaos, is
```
 e^(−α²σ²)[sinh(α² C_i(h)) − α² C_i(h)] .
```
Independence across species leaves a factor 1/4 when summing these four expressions. Since |C_i(h)|≤σ², its ℓ¹ norm is at most Cα^6 Σ_h |C_i(h)|³. Finite-torus Hausdorff–Young with inverse normalized DFT gives ||C_i||_(ℓ³(count sites)) ≤ (V^-1 Σ_k L_i(k)^(-3/2))^(2/3). The nonzero fine-momentum shells sum to O(1) by ω≳|k|² on the first zone (four-dimensional integral of |k|^-3); the zero adds O(t^(3/2)/V)=o(1) on the two calendars. Thus the higher-chaos covariance's Fourier supremum is O(α^6), and the same is true after applying **any one translation-commuting PSD contraction in its Hilbert indices** such as A. Pairing with the smooth test's uniformly bounded Fourier ℓ¹ norm costs O_F(a^-2α^6)=O_F(a), because t≥1/a. No signed high-chaos contribution, stochastic heat cutoff, or source cross term is omitted. The bounded scalar comparator, though still not a compact Wilson field, consequently realizes the same nonzero fast quartic contact with the key boundedness, locality, conjugate-source, small-Dirichlet and extensive-susceptibility properties simultaneously.

**Reproducible finite guards.** `python3 -I -B verify_hodge_gaussian139.py`: 625 exact momentum-vector quadratic and quartic tensor fixtures; 12 physical scaling coefficient guards. Native Lean 4.36/mathlib `lake env lean -t0 -DwarningAsError=true HodgeGaussian139.lean`: three finite declarations for the tensor contraction and axis/bisector discriminator, all only standard propext, Classical.choice and Quot.sound. Gaussian heat flow, Fourier summation and higher-chaos estimates above are analytic, not formalized in this Lean file.
