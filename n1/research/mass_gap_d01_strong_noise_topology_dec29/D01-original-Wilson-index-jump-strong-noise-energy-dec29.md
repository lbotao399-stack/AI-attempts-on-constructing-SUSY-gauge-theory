# Exact strong-noise quadratic threshold for a genuine admitted raw Wilson-index jump

Research only. Complements actual auxiliary normalized noise strong mark 991f1106… and local occupied rank-resolved charge projection a3d694f7…. Applies to a comparison of actual **admitted same-lattice raw fields** (in particular predictor vs actual noisy output when both obey original Wilson gap), not arbitrary repaired reference comparisons. Same original SU2 adjoint Wilson kernel, spin seams, fixed coupling/noise law. No grade.

## 1. Exact norm and Hilbert–Schmidt difference from the true Wilson stencil

On a periodic four-torus of side ≥3, keep the actual spin signs in all shifts, which are identical for the two fields U0,U1. Let r_e=||1−U1,e U0,e^-1|| in the fundamental operator norm (equal to the normalized chord r of November for SU2). Write H_i=Γ X_i with actual mass-one Wilson X=3I−Σ_μ(P_{μ,-} T_μ+P_{μ,+} T_μ†), up to the common choice of gamma sign, P_{μ,±}=(1±γ_μ)/2 spin rank2. Both shifting terms commute with their spin projectors, and Γ is unitary. For one μ the two terms with ΔT_μ,ΔT_μ† have mutually orthogonal input/output spin spaces, so the operator norm is exactly ||ΔT_μ||. The color adjoint difference satisfies ||Ad U1−Ad U0||≤2 r_e. Thus

||H_1−H_0||≤Σ_μ ||ΔT_μ||≤8 max_e r_e.                   (1)

For the squared Hilbert–Schmidt norm, forward and backward displacements, and different coordinate orientations, occupy distinct site blocks on sides ≥3. Each changed positive link contributes once forward and once backward, both spin rank2 projector norm squared2. Therefore exactly

||H_1−H_0||_HS²=4 Σ_(positive links e)||Ad U1,e−Ad U0,e||_HS,color².

For relative fundamental eigenvalues e^{±iα}, the color norm squared is 8 sin²α≤8 r_e², since r_e²=4 sin²(α/2). Consequently

||H_1−H_0||_HS²≤32 Σ_e r_e².                            (2)

All spin signs cancel in these norms. The same formula holds if only a subset of link differences is included in the Wilson stencil difference. No estimate of an inverse of fine D, no displacement multiplicity factor from volume.

## 2. Strong mismatch energy lower bound independent of number of tiny differences

Assume H_i have their true admitted smallest-singular-value gaps g_i>0. Let d be absolute difference of their positive spectral ranks. The original trivial-center index theorem makes a nonzero d≥4 and divisible by four. Use any fixed threshold 0<n_*<g_0/8, and split actual changed positive links into small r_e<n_* and strong r_e≥n_* (equality included). Form the intermediate Hermitian matrix H_mid=H_0+Δ_small, the exact Wilson stencil using U1 on small links and U0 elsewhere. No need that this hybrid obey the plaquette collar: (1) directly gives operator perturbation ≤8 n_*, hence the straight Hermitian path from H0 preserves gap and rank, and H_mid has gap≥g_0−8 n_*.

For two Hermitian matrices the Hoffman–Wielandt eigenvalue bound in increasing order gives ||A−B||_HS²≥Σ_i (λ_i(A)−λ_i(B))². Here at least d eigenvalues of H1 and H_mid at corresponding ordered index have opposite signs, each separated by g_1+g_0−8 n_* using the two actual gaps. Apply (2) to their difference consisting exactly of the strong links. It yields

Σ_(e:r_e≥n_*) r_e² ≥ (d/32)(g_1+g_0−8 n_*)².          (3)

This is a genuine **strong** discrepancy energy lower bound, not a total which could be diluted over arbitrarily many tiny links. It is true regardless of changed support size, same outside a local region or not. If desired apply to a comparison restricted to one actual changed region with common exterior, since outside both endpoints r_e=0. Any allowed relative gauge transform of one endpoint preserving actual spin structure and exterior agreement also preserves rank; the bound holds for those transformed link differences as well. It does not say that a given raw relative discrepancy is itself a gauge-invariant topology-only observable; in the predictor/noise application the actual relative product is the prescribed noise gauge-covariant variable.

## 3. Application to the actual normalized auxiliary noise when the RAW predictor and output are both admitted

At a genuine history step let U0 be the actual predictor Q_b(V) on the coarse lattice and U1 the actual noisy coarse U, with the prescribed shared samples/tags and normalized §7.1 law exp[−βκ s(U_b Q_b(V)^−1)] divided by the original noise normalizer. If BOTH predictor and noisy output fields satisfy the original Wilson gap and trivial-center rank theorem, their raw index difference of |d| gives by (3) an actual strong-noise energy in the same recorded variables

N_strong=Σ_(b:n_b≥n_*) κ n_b²/2 ≥ κ d (g_1+g_0−8n_*)²/64.               (4)

The true noise coordinate is n_b=r_b, so no comparison of endpoint repaired curvature to bare action is required for this **specific raw predictor→noise** class. If the index change is localized to an actual selected region of noisy bond differences, the strong noise contributors lie in that actual region; the original compulsory energy owner must include them, per Lemma10.3. When its hypotheses/true assigned component hold, (4) feeds directly into the enhanced actual noise required-product estimate of 991f1106… (1)–(2), with all root/guard registration kept. If strong bonds extend over multiple seed components, a local charge comparison may first group the actual interacting supports; no multiplication of independent seed probabilities.

For the original admitted full cap the actual HJL Wilson bound gives gaps g_i≥1/sqrt2 (as in Rotation9b74… or A09 index gap), or use any weaker already formal checked actual gap with corresponding constants. Take n_*=g_0/80 with g_0 a fixed common lower gap value, e.g. 1/(80sqrt2); if d≥4 and both gaps≥1/sqrt2, then N_strong≥0.1128125 κ by exact arithmetic (1.9/sqrt2)^2·4/64=0.1128125. The corresponding strong energy rate on the actual selected β/log(1/a)→3/π² is any b below 3 q·0.1128125 κ/π². If the already prescribed κ happened to exceed roughly 61 for q=.97, this lower alone would pay b>2 for that local raw noise-induced rank jump. On smaller caps with larger gap the required κ decreases (do not alter the actual κ). There is no assertion that the original fixed κ meets this threshold, nor permission to choose it retroactively. If U0 or U1 is not admitted, or the charge difference is instead raw fine→coarse predictor, or an artificial repair/compatible-reference difference, this donor does not apply directly.

## 4. Scope

This supplies a nontrivial quantitative sufficient topology→strong actual noise energy bridge for raw admitted predictor/noise differences (including a localization to actual changed bonds). It uses actual finite Wilson matrix rank and exact strong discrepancy field, without mixing source histories or relying on a topological charge conjecture. It complements the exact combined endpoint cube-action threshold and the original pre-summation full-quadratic noise mark. Constituent remaining work: prove actual charge-changing local occupied comparison events reduce to this genuine raw noise class or a true bare/fine strong energy class; handle nonadmissible predictor/raw output and repaired coarse references; verify actual fixed κ and source norm/complete multi-Probe recursion. It is not a proof that every local region contributing to wrong integer charge has the bound (4). No higher ultrasoft, arbitrary sharp full-family variation, kinetic high complement, or grade claim.
