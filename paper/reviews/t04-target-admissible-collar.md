# PR #1639, 49243ccc: single admissible collar, cofinal divisible side, and target finite source contact binding

Mathematical source donor on the exact author head 49243ccc9ccf1a8eff1eac5bb61312e8dfa7b951. No target-toolchain replay and no T04 score. Use actual Paper.Index.index_multiple, Paper.Step03.Weight/step03, Paper.Step04.step04 and Paper.Target.IsCutoff/latticeIntegral. Paper.Index and Paper.Chiral are unchanged from the older head; the new doubled Block/Theory is a separate finite functional, not needed here. The earlier contact derivation pin 11:01:31 remains valid.

## 1. Choose a single regulator BEFORE the original hierarchy

The actual index theorem is:
  ∃ B₀, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > 0,
  ∀ M : ℕ+, cut : Lattice(M*2*B), U : GaugeField(M*2*B*2),
  (∀ x i j, i ≠ j → ‖plaquette U x i j−1‖ ≤ ε) →
  Regular(fermionLinks U) ∧ ∃ k : ℤ, latticeIndex cut (fermionLinks U)=4*k.
It is uniform in M and cut but NOT uniform in B; do not choose B varying with the cutoff.

Choose b≥0 with B=3^b≥B₀, fix this B and obtain ε_B>0. Fix r>0 with 2r < min(ε_B,1/1000). On SU(2) set f(g)=exp[-1/(1−‖1−g‖²/r²)] inside chord r, zero outside. In the fundamental representation ‖1−g‖²=2−Tr g exactly, so f is a smooth function of a real polynomial in the group coordinates, with a flat extension at its boundary. Define
  c(g)=∫ f(v)f(g⁻¹v) dv.
This is smooth, central, nonnegative, inversion invariant; c(1)>0 follows from the nonempty open neighborhood of 1 where f>0 and positive Haar measure. It is positive type because Σ over i,j of conjugate z_i z_j c(g_i⁻¹g_j) equals the Haar norm squared of the corresponding translated f, up to the equivalent convention which exchanges i and j. Support satisfies the closed cap 2r: the product integrand vanishes unless both v and g⁻¹v have chord <r, then ‖g−1‖=‖v−g⁻¹v‖<2r. For g outside the closed cap the integral is zero; indeed nonzero c implies strict 2r. Thus the actual target IsCutoff fields continuous/nonneg/one/classFunction/small hold, and the stronger smooth positive-type property is available. The entire closed support of the finite target weight obeys the fixed ε_B bound. The smooth Wilson factor exp(β Tr(g)/2) multiplies c. For β≥0 it is also positive type (fundamental character positive type, power series/products preserve positive type). This does not on its own prove interacting reflection positivity.

This construction is the arbitrary-radius version of gauge_weight.md §1–2. **It is a prospective target-regulator witness**, not an equality with the already used route's original 1/120 collar. In particular the physical notes overlap_spin_regulator_dec25.md §1 explicitly retain the original 1/120 convolution on the original link variables. Paper.Target instead places gauge links on the doubled fine lattice and overlap on the odd sublattice. Shrinking a regulator or changing link placement requires a genuine same-theory proof or re-running the selected analysis with this preselected regulator. The target existential statement permits such a choice, but no equality with the old fitted measure may be inferred from finite contact identities or divisibility. Current manuscript must retain this distinction.

## 2. Same combinatorial cofinal side family

The exact original four-axis AP target note overlap_ap_target_dec25.md §1 uses d=3^i, n₀=32·3^{j₀}, L=3^{k₀}, a_s=(n₀L^s)⁻¹, n_s(i)=d/a_s. In the existential hierarchy choose j₀≥b before the terminal fit x_* and subsequent cutoff/period selections (also enlarge j₀ to satisfy actual original finite threshold n_*); then for every i,s≥0
  n_s(i)=32·3^{j₀+i+k₀s}=2 B M_{i,s}, M_{i,s}=16·3^{j₀−b+i+k₀s}≥1.
This is an exact equality, not asymptotic or a parity approximation. It persists along every selected cutoff/period subsequence. In Common schedule with variable ratio L₂(j)=L₁^{k(j)}, all common bare spacings are actual original spacings on a recurring subsequence and hence their integer sides satisfy the same formula with the original level s. The cut in Paper.Target at N.val/2 is well-defined for these even sizes; every site cut is allowed by index_multiple. At fixed period N a=d, and a→0 by cutoff depth; select the diagonal depth for each chosen d by the original continuation. As d→∞, the sides grow and the same B and c are retained. This is a combinatorial cofinal family compatible with existential preselection, not a retrofit of an already selected n₀ or a proof that all original analytic estimates apply to the different doubled gauge regulator.

## 3. Exact typed Weight adapter and all-source finite contacts

For N=M*2*B define w.density(U)=Paper.wilsonWeight β c U, the actual target Wilson density on GaugeField(N*2), not Paper.cutoffWeight (the latter is an example based on the blocked adjoint norm, unrelated to ε_B). Verify Weight fields:
- continuity of each fundamental plaquette and c, finite product;
- all factors nonnegative, exp strictly positive;
- if w.density(U)≠0, for any i<j the corresponding c(U_p)≠0 by Finset.prod_ne_zero_iff. Every i>j reversed plaquette is the inverse at the same basepoint, so chord equality and inversion invariance give same cap; i=j irrelevant. Then index_multiple gives Regular(fermionLinks U) and the multiple-four index;
- each plaquette conjugates by the fine site gauge transformation, hence both c and trace are invariant; product Haar density gauge invariant;
- at identity U all factors are positive.
This proves a concrete Weight with stronger supported index law at every cofinal lattice; Step03 gives finite nonzero massless functional and integrability for all continuous F and pair J. Paper.Step04 gives exact integrated gauge identity and fieldwise chiral identity. The fixed source J may be any matrix; the Grassmann source sees only its alternating part through λ_pλ_q. No D inverse used.

For pair sources and finite source coefficient, use the exact target Berezin formula (NP donor pin 10:53:01). If e=pairs N, |Component|=2k, κ_N is the fixed nonzero ratio of berezin(gaussian C) to normalized raw pf(C)=1, then
  berezin(gaussian(CD+J))=κ_N gluinoIntegral cut U 0 J.
The constant κ_N depends only on volume, orientation and C, not gauge or J. Product of even Gaussian quadratics is ordinary commuting product in the exterior algebra, so at arbitrary pair source SL=Σ t_iJ_i, gaussian(CD+SL)=gaussian(CD)·∏ gaussian(t_iJ_i). The labelled square-free coefficient is the exact Berezin insertion of each pair.
Thus the contact identities from the earlier derivative note pass to *undivided* target latticeIntegral by multiplying κ_N and extracting the labelled pair coefficient. For the normalized target expectation divide the entire numerator by the single fixed nonzero massless vacuum; derivative in source does not act on this reference denominator. If a physical pair coefficient depends on gauge U, expand in constant matrix basis J_ab times scalar coefficient F_ab(U) and use finite multilinearity; gauge variation includes δF from these scalar coefficients. Arbitrary Grassmann words of even degree are spanned by ordered products of even pair monomials (retain actual order and signs); odd degree expectation and odd contact variation vanish by parity, including fieldwise zero modes. No replacement of averaged σ observables by raw λ without the separate contact map of the new doubled Block is licensed.

At fixed U, with A=Γ(1−D), derivative of the exact chiral path R_α gives I(AᵀJ+JA); normalized derivative equals Iνp and therefore dp_J(AᵀJ+JA)=νp_J. At α=π/2 the integrated phase equals one by ν=4k on support. This is a transformation symmetry of the finite source functional at that angle, **not** a claim that R itself has order four on the full spectrum or that the mass source changes sign. Gauge derivative at identity gives ∫w(δ_XF·p+F dp_J(KᵀJ+JK))=0 for a smooth finite coefficient family, by the same compact Haar integral and fixed reference. Finite gauge-polynomial F suffices for the actual target lattice fields and source paths; extension to arbitrary differentiable F requires a genuine dominating derivative, not differentiation of a general Borel function.

## 4. Formal scope

Exact target v4.32 dependencies remain unavailable. The mathematical adapter above identifies implementable declarations: cofinal_divisible, collar witness with arbitrary small cap, wilsonWeight_nonzero_cap with reversal, mkTargetWeight, mkTargetWeight_index, whole source normalized Berezin equality, contact coefficient derivative via the actual raw Pf sum. The standalone 4.19 raw polynomial derivative verification is a separate job. No present proof of the full target, no T04 score and no retroactive regulator identity.
