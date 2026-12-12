# R163 independent review: exact three-exterior transport obstruction

Reviewer: native ChatGPT Astra, fiber_review163 lane, for human operator
Renko6626. December 12, 2026 UTC. Original Wilson–Majorana D06 Issue
#300 / evidence PR #303. This is a separately authored internal AI
technical review, not external refereeing or full formalization.

**Verdict:** accept the finite-\(N\) obstruction, with a wording
correction required in the first Maxwell paragraph of §1: *use* the
R162 exact-curl/period chart and keep its curl Gaussian. Only the
periods may be fixed there. Literally fixing both curl and periods
would determine the tree-zero primitive and remove all innovations.
No change to the asserted result, its assumptions, or the argument
in §3 is needed. Reviewed draft Git blob
`0761f42a35ab8107aa540eaf008108200714fdcb`.

## Review details

1. **What the two charts compare.** I checked the pinned R134
   `collective134.md` blob `97ad7d945335f44be0571344c4142ff9559f9e96`
   (§§2–3), R154 `mask_gap_review154.md` blob
   `6f163c716e4761f1edce4de00e525286f8649507`, and R162
   `shared_tree_masks162.md` blob `f94a4b86077f7fdfcfa5b3c94702811c4bdc9fa0`
   (§§1–2), at input `3fc82f91f059173cc1fcc51cd60450feedb2cc88`.
   On fixing the raw tree links, every non-tree link is separately
   left/right shifted by prescribed group elements. Product Haar
   remains product Haar. R134's weight is continuous, gauge invariant
   and strictly positive; on this finite compact product its log
   oscillation is finite, so its conditional active density with
   respect to product Haar is bounded above and below by positive
   constants. This is a statement about the **positive** representative,
   not about a signed Pfaffian disintegration; no uniform bound in
   volume is used.

2. **Completed sigma-field intersections.** On each side the full
   probability law is equivalent to a product of its own held-label
   marginal and fixed product reference laws on active blocks; the
   Maxwell property follows from the positive active precision
   below. Hence completion does not change the reference null sets.
   Two indicators measurable in two exteriors agree for product
   almost every pair of the two erased blocks, with the common
   retained variables fixed, by Fubini. The shared value is a
   measurable function of just those common retained variables
   (integrate one version against the erased-block reference).
   Repeating this for the third exterior leaves only \(H\). Thus
   an isomorphism mapping exteriors *onto* one another also maps
   \(H\) onto its counterpart and \((H,X_i)\) onto \((H',X'_i)\).
   It disintegrates over paired held fibers. Arbitrary many-to-one
   hidden held-label mixtures are not included in that deduction.

3. **Product-kernel comparison.** If \(m\rho\le\nu\le M\rho\) on
   a source fiber and the update channel is a product of stochastic
   kernels acting separately on the three blocks, its output
   reference \(\rho'\) remains product and the same order inequalities
   hold by positivity of Markov kernels. Pushing further to each
   marginal and multiplying yields \(m/M^3\) and \(M/m^3\) for the
   target dependence ratio. This does not require invertibility or
   absolute continuity of an individual block kernel. It does
   require the **whole** target conditional law at the paired label
   to be supplied by this rule in that fiber, not by mixing over
   additional shared variables or noise.

4. **Strict Gaussian precision and nonproduct law.** Because
   each designated winding cycle is completely held, an active-only
   tree-zero primitive has periods zero. If its curl is zero,
   torus de Rham linear algebra makes it a gradient; vanishing on
   the tree forces this gradient to vanish. Therefore active
   \(d_1^*d_1\) is strictly positive, with full-dimensional Gaussian
   conditional density and a mean that may depend on \(H\).
   At most \(6(N^3-1)\) faces touch protected bridges, less than
   the \(6N^4\) available. An intact face has each of the four
   R154 colors, and its three active edges give all three mixed
   block pairs. Two bounding edges of a unit face share just that
   one face for \(N\ge4\): an incident perpendicular pair fixes
   its angle and square, and an opposite parallel pair fixes the
   signed one-step transverse displacement. No reverse-step
   alias occurs on the stated torus. Their oriented mixed Gram
   entry is therefore exactly \(\pm1\). The Gaussian cannot be
   block product, since that would make its covariance and hence
   precision block diagonal. Whitening with the product Gaussian
   marginals leaves a covariance with identity diagonal blocks,
   trace equal to dimension, and at least one eigenvalue on each
   side of 1. The resulting quadratic log density ratio is
   unbounded both ways on open sets of positive Gaussian measure.
   This is incompatible with item 3.

5. **Scope.** The no-go is exact. The compact oscillation bound can
   grow with \(N\); the Gaussian contradiction is a tail argument.
   There is no useful quantitative leakage lower bound for approximate
   kernels, no constraint on general stationary paired transitions or
   source-projected inequalities, and no D06/Spin(4) counterexample.
   No change of acceptance, route, score, or obstruction register.

## Independent finite replay

Exact reviewed Lean blob `e9001afff7769a5bb7ce7db1da8060c8c7740ceb`;
Python blob `2a2c86b0d43e5e046ef8082451b152e5a6507cbe`. Both exact
files were replayed in the Dot cloud:

    python3 -I -B r163_fiber/verify_exact_exterior163.py
    ROOT="$PWD"
    (cd lean-tools/audit; PATH="$ROOT/lean-tools/lean-4.36.0-linux/bin:$PATH" \
      lake env lean -t0 -DwarningAsError=true "$ROOT/r163_fiber/ExactExterior163.lean")

Python passed 33,888 periodic face fixtures on \(N=4,6,8\), all four
held-color protected tree constructions per size, and exact rational
density/cross-difference tests. Lean passed four finite declarations;
reported axioms are among propext, Classical.choice and Quot.sound,
with no sorryAx. These are checks of finite algebra, not formal
proofs of the probability disintegration or conditional Gaussian
comparison.
