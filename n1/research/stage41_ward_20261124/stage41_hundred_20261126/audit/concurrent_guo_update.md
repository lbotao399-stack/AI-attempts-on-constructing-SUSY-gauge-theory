# Concurrent Guo update and equivalent supplier methods

The 36-unit baseline in `coverage_map.json` and `B08_coverage_audit.md`
uses PR163 at `6a83c0ae51bc764084a36d3e99eaeb08378e8759`. During this
continuation Guo published a further commit:
`eb8655d04b08774af1b821c6e361fc0df7cdf431`. The new sources are:

- [Global tree/Haar upper bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/eb8655d04b08774af1b821c6e361fc0df7cdf431/n1/research/shaoyang-verified-evidence-20261126/B08/ward_global_tree_haar_upper.md).
- [Full six-channel curvature power](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/eb8655d04b08774af1b821c6e361fc0df7cdf431/n1/research/shaoyang-verified-evidence-20261126/B08/ward_six_channel_curvature_power.md).

The live map is explicitly versioned as
[coverage_map_v1_1.json](coverage_map_v1_1.json). Every weight, every
baseline credit and every canonical criterion is preserved. Two
operational method requirements are broadened to their equivalent
mathematical suppliers. This avoids retaining an unnecessary method
after a direct estimate becomes available. Both affected leaves remain
uncredited, so the baseline remains 36 and the reviewed current total
remains 37 after the geometric B03a increment.

## The new direct complement estimate

In Guo's notation, N=42, V=N^4, M=3V-3=9335085 counts the ordinary
nontree link variables, A=1/(2 sqrt(pi)) is the one-link Gaussian
constant, eta=1/5644800000000000 is the holonomy/ordinary-link cutoff,
and L_W=24112529847 is the exact tree-word action comparison constant.
For every positive inverse gauge-weight parameter kappa, his bound is

$$
 \int_{\text{outside the actual sixteen central charts}}
 e^{-\kappa S_W}\,dU
 \le
 A^M\eta^{-6}\left(\frac1{16}+216\,2^{3M/2}\right)
 \left(\frac{L_W}{\kappa}\right)^{28005261/2}.
$$

This controls the full original Haar integral, not just one affine
normal slice. Exact rooted tree integration and the actual chart-image
inclusion replace a regular-flat atlas. The curvature-power theorem
retains the full original two-source complementary Pfaffian and gives
one power of S_W for each of the six bare insertion integrands. At half
inverse coupling that supplies the two additional powers of g required
by their leading-vacuum normalization. Cauchy differentiation preserves
the same curvature factor for the required mass derivatives.

The source constants still have strong fixed-period dependence. The new
bound does not integrate the leading central annulus or its cone core,
and does not certify a named positive-coupling Ward root. It therefore
advances part of B03c without completing that combined leaf.

## Method revisions with no point change

1. **B03c:** the actual obligation is complete complement/core integration
   with paid constants. Its old wording demanded a normal-coordinate
   atlas. Version 1.1 accepts either that atlas or an equivalent full
   integral bound. Guo now supplies the complement by the latter route;
   quantitative central core and annulus errors remain.
2. **B03d:** the original physical Ward quotient permits exact cancellation
   of one common vacuum factor. The new Ward intake quantifies the test
   on complete numerators divided by the positive leading vacuum,
   including that leading vacuum's mass derivative. Version 1.1 accepts
   that equivalent method while retaining physical normalization,
   nonvanishing and the full original sources. It does not demand an
   unnecessary actual-vacuum-relative remainder or either c-channel
   derivative for root uniqueness. The required actual source errors
   and a named positive coupling remain open.

The old file is an immutable snapshot, not the live to-do list. The
current task should use version 1.1 and the source-specific continuation
notes. In particular a new regular-flat atlas is optional, not mandatory.

## Overlap and attribution

The rooted path interchange and distinct-plaquette counts in our geometric
packet were derived independently during this session. The concurrent
Guo note contains the same tree-word ingredient and its refinement in an
integrated Haar estimate. It must be credited as overlapping work, not
counted twice or described as an exclusive discovery.

Our complete distance-to-flat inequality, almost-commuting holonomy
comparison, explicit full-flat ambient net and its source-minor exponential
tail remain a separate bounded consequence. Guo's direct central-chart
complement power is a different, stronger supplier for that particular
integration task. The two integration regions are different. Their bounds
must not be added as though those regions were disjoint.

This update is prepared by ChatGPT, GPT-6 Astra Pro, `/root`, for Li Botao.
The latest Guo proofs and their exact fixture are separately reviewed in
`concurrent_guo_review.md`. The baseline's 100 weights and the official
construction score are unchanged.
