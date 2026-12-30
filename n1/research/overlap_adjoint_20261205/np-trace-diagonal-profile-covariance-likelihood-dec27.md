# Compatible diagonal profile variation of actual Gaussian comparison and likelihood rows

Independent OpenAI Dot /root/944_ward_math, 27 December 2026 UTC. Research only. Companion to np-trace-frozen-window-score-marked-first-moment-dec27.md and np-trace-localized-actual-bond-score-Gaussian-envelope-dec27.md.

## 1. Exact family preserving all selected marginals and zero cross-covariances

Use the actual affine coordinate comparison of Components §2 (overlap_occupied_components_dec24.md, 78e89b5f5123d3c7a9104642d7f2c4751a5217e4). Its mean abar, precision row geometry, comparison C, windows, tests, and real chart remain fixed in the input β; at homogeneous β the physical fine coordinate a has Gaussian comparison law with mean abar and covariance Σ=C/β (comparison parameter g=y^-1/2 fixed). Integrand §3 (2d7533f6e81eb64d8a9b608248764072445d4367) requires the SAME selected covariance windows/likelihoods; disjoint enlarged supports have exactly zero cross-covariance. Reset (7) (24c9d1a2838b102f244d857bf10b0a29ab61f043) retains the exact Gaussian normalizer and flat precision determinant.

For profile h assigned at the actual fine-coordinate roots (all Lie/color components of one coordinate get the same h), put H=diag(h_i) and define at real ε near zero
   D_ε=diag[(1+ε h_i/β)^−1/2],
   Σ_ε=D_ε (C/β) D_ε.
Keep abar fixed. This is an exact normalized Gaussian family on the same coordinate slice. For uniform h=1 it is precisely C/(β+ε), the homogeneous law of Components §2. For every selected coordinate set I, Σ_ε[I,I]=D_{ε,I}(C[I,I]/β)D_{ε,I}, hence it is compatible with every restriction. Any exact zero cross-covariance is preserved, including zero between one component and a union of others. No new conditionalization or mixing of window histories is involved. This differs from inhomogeneous physical precision inversion, which generally destroys those exact zero blocks.

In a selected marginal I, write z=a_I−abar_I, C_I=C[I,I]. Its normalized density derivative at fixed a is exactly
  S^G_{H,I}=(Tr H_I)/(2β) − ¼ z^t(H_I C_I^{-1}+C_I^{-1}H_I)z.
Check: Σ_ε^{-1}=β D_ε^{-1}C_I^{-1}D_ε^{-1}, whose derivative is ½(H_I C_I^{-1}+C_I^{-1}H_I); derivative of −½ log det Σ_ε is Tr H_I/(2β). The quadratic expectation equals the normalizer derivative, since E zz^t=C_I/β. For h=1 this is d_I/(2β)−(1/2)z^tC_I^{-1}z. It is the derivative of the actual homogeneous comparison measure, including its full determinant prefactor, not that of a separate chosen approximate law.

For the exact full likelihood L on that branch set L_ε=L dμ/dμ_ε. Then μ_ε L_ε=μ L pointwise. Thus its compensating derivative −S^G_{H,I} exactly cancels the reference-law derivative, on EVERY branch separately, even before summing masks. This is independent of the normalized auxiliary compact gauge noise score, which has zero *conditional mean* after summing the history. For the original physical profile perturbation multiply the original uncompleted price factors as in prior note; the above is just a freedom to rewrite the same integrand. At uniform h the added reference-law variation agrees with Components §2's homogeneous Gaussian derivative. The location-dependent perturbation is used only for a derivative, not for a new fitted RG trajectory.

## 2. Explicit ratio derivative split in the actual coordinates

Let r(a,B)=L a+f(B) be the stacked affine physical rows entering Components §2 (the original fine gauge price plus predictor noise rows, with stiffness factors included; this L is the affine row matrix, not the likelihood). Then A=L^tL, j=L^t f, residual u=L abar+f. Physical profile variation of row coefficients is governed by H^r=diag(h_i^r) attached at the actual original physical row roots (distinct from the coordinate H). At fixed abar the first derivative of the physical quadratic exponent is −½(u+Lz)^tH^r(u+Lz). The normalizer change of compact noise is handled exactly from its known price moment, and collar/Haar factors are β-independent. The compensating comparison exponent derivative adds +½ z^t W z, W=(HC^{-1}+C^{-1}H)/2, plus the opposite normalized Gaussian determinant derivative. Thus total ratio-exponent derivative has the three exact pieces
  −½u^t H^r u,
  − z^t L^t H^r u,
  +½ z^t[W−L^t H^r L] z.
These are the physical-source version of the residual, linear and quadratic ratios explicitly displayed in Components §2.

At the quadratic pair (j,k) the following elementary identity is exact:
  [W−L^t H^r L]_{jk}
   = (h_j+h_k)/2 · (C^{-1}−A)_{jk}
     + Σ_i [(h_j+h_k)/2−h_i^r] L_{ij} L_{ik}.                 (A)
The first term differentiates the *original ratio row* with an endpoint-averaged profile. The second is an explicit derivative-profile correction in actual physical row supports. There is no assertion C=A^{-1}. In particular (A) is valid for cut covariances and any frozen deficit choice as long as the same original row and marginal coordinates are used. Similarly
  [L^tH^r u]_j = h_j (L^t u)_j + Σ_i(h_i^r−h_j)L_{ij}u_i,
and the constant residual derivative is literally a sum over original physical row roots. At h≡1 all correction terms vanish and the homogeneous β derivative of Components §2 is recovered exactly, including its normalization. The quadratic pair factors preserve the original order and no factor repeated due to a shared endpoint is removed.

This gives a constructive re-expression of local likelihood derivatives: no new independently chosen covariance, no arbitrary unmarked-mask retuning, no differentiation of hard indicators. The extra terms are actual same-source differences of profiles. If the original selected ratio pair is a difference of lifted rows with endpoint data, its first term retains that exact operand and flags; the second keeps the original physical residual row and its two endpoints. Any output reanchoring then has a first spatial moment interpretation, rather than trying to infer it from Cauchy for a global sum.

## 3. Volume-independent first moment bound for diagonal scaling score and new quadratic remainder

Finite window covariance localization lemma. Suppose C is symmetric positive, cI≤C≤CI (fixed constants), with exact zero entries beyond distance R=O_L(b) of its coordinate roots. Every principal marginal C_I inherits the same bounds and range. Put λ=(C+c)/2, T=I−C_I/λ, then ||T||≤r=(C−c)/(C+c)<1 and T^n has range nR. The identity C_I^{-1}=λ^-1 Σ_{n≥0}T^n gives
  |(C_I^{-1})_{jk}|≤[λ(1−r)]^-1 r^{ceil(d(j,k)/R)}.
Counting four-dimensional shells with uniformly bounded Lie slots per site yields absolute weighted row sums with first distance moment bounded by O_L((1+b)^5), or a fixed larger power with the selected cover margins. Rate c'/R remains positive in b-block distance; no volume factor. The same proof works for arbitrary I including a union of hard arguments: it does not assume conditional covariance equal to the full inverse submatrix. For exponentially localized C rather than finite-range, the analogous weighted inverse follows by conjugating by e^{δ d} with a small δ and Neumann inversion in the weighted norm; existence of the required exact short range and common spectral constants must be checked on the actual selected windows.

The centered reference score for one coordinate root j can be written as
  h_j [1/(2β)−(1/2) z_j(C_I^{-1}z)_j]
and summed over j. Its L^k norm at any fixed k is ≤C_k|h_j|/β by bounded covariance and precision; the absolute per-pair estimate has the first moment just established. On the actual good chart, where z entries bounded by p_s t_s, its differentiated normalized coordinate form is bounded by p_s/β_s. If h_j is a profile difference to the output component root, multiply by a_s||∇h|| times rooted length. The compensating normalizer is local and contains precisely the same coordinate roots; scalar extraction preserves labels. The extra terms in (A) have the analogous profile-gradient factor with the actual affine row geometry, provided Σ_i,j |L_{ij}| times the relevant local distance weights is bounded by the donor row bound. For example with a profile on scale a_q,
  |(h_j+h_k)/2−h_i^r|
    ≤ (a_s/a_q)||∇h||∞ [d(j,i)+d(k,i)]/2.
Multiplication by z_j z_k on protected chart costs p_s/β_s, or with the common Gaussian L^k bound costs C_k/β_s times the explicit row coefficients. This estimate keeps all actual shared-coordinate factors. A fixed number of Gaussian polynomials fit in the same reserved marginal moment estimates of Components §4, where ratio product, tail event and density score use fourth/fourth-root/second moments. The same rare attachment caveat as the previous note remains for changed eligible supports; no indicator derivative is needed because D_ε changes covariance on the fixed original real coordinates, not their thresholds.

## 4. Exact limit and remaining work

The new contribution is a compatible reference-Gaussian profile variation plus the explicit ratio-derivative decomposition (A). It removes the previous obstruction that an inhomogeneous physical covariance inversion may violate the actual window zero blocks, and gives a candidate coefficient-local (rather than global Cauchy) route to the ordinary derivative comparison. It does NOT yet prove a complete derivative of every selected likelihood factor: the exact donor factorization into frozen deficit, window precision, normalizer rows and ordered ratios must admit the row split (A) on every selected support with sufficient absolute first-moment reserve. In particular a compensated Gaussian marginal identity at the intact branch does not alone prove that the differentiated ratio expansion respects the separate-term mask assignments after optional tests are deleted. Need verify fixed window covariance spectral/range bounds and actual L row moments on those branches, and track derivative corrections through the two connected sums and reset/wave normalizations. The physical lower/column transfer and rare assignment conditions in the preceding notes also remain.

No absolute physical anomaly coefficient, no all-order NP correction and no score change are asserted.
