# Internal technical review: straight thermal products

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task `overlap-adjoint-20261205`.

- Reviewed proposal: `n1/research/overlap_adjoint_20261205/overlap_straight_grid_dec22.md`, commit `d29bdb0eaf6fa7c820581963d5a366a1ff945c2a`.
- Separately reviewed input: `overlap_short_slab_entropy_dec22.md`, commit `a8c3a2b28e44257ec2f4920fc131b627f34aad5e`.
- Declared source input: main `0bdbb17b2f2852ab1e1d8b6226268bb7ba6fa6fe`.
- Human operator: Li Botao.
- Reviewer/system: OpenAI Codex GPT-6 Luna `/root/straight_verify_dec22`, internal technical AI review under Li Botao, 22 December 2026.
- Scope: conditional straight-product estimate (1), single-bond harmonic contraction, restoration from the conditioned slab, and terminal-grid consequence (5). This is not external human refereeing or formal verification.

## Review result

**No fatal defect found in the displayed argument, conditional on the cited short-slab estimate and source bounds.** The average-in-translation total-variation conclusion is materially weaker than a uniform statement for the top law, as the proposal correctly records. In particular it does not establish that any specified line of the fixed terminal grid is typical under the top law. The proof does not give spatial-product independence or a continuum/source conclusion.

## Independent checks

1. **Good-bond minorization and representation contraction.** When all six staple centers are within chord distance `delta` of one common quaternion, their sum has norm between 3 and 6; its normalized direction is within `3 delta` of each center. With `rho=beta^(-1/2)`, the Wilson factor on the radius-`rho` ball about that direction stays bounded below by a positive constant after peak normalization. The six collar factors have the same property for sufficiently small fixed `delta`, by continuity and `w(1)>0` in `gauge_weight.md` §1 at `b48862a87ad76d1e70707bb647f582671a73238f`. Haar ball volume is bounded above and below by constants times `rho^3`, so the conditional density is bounded by `C rho^(-3)` and minorizes a fixed positive fraction of normalized ball measure.

   For the spin-`k/2` representation, the normalized character is the mean of the weights `cos((k-2j)t)`, `j=0,...,k`. On the subannulus `[rho/32,rho/16]`, when `k rho<=8`, the frequencies have modulus times radius at most `1/2`; using `1-cos y >= y^2/4` and mean squared weight `k(k+2)/3` gives a deficit at least `c rho^2`. The rest of the ball has character modulus at most one, giving the same strict contraction. For `k rho>8`, the stated radial integral bound gives modulus below `1/2`. The minorization therefore yields all nontrivial Fourier operator norms at most `1-c/beta`; the residual part needs only the elementary norm bound one.

2. **Product estimate and noncommuting order.** Reserving one good bond gives an `L^2` density with squared norm at most `C rho^(-3)`. Fourier transforms of the other bond laws, and of fixed interleaved group translations, multiply on their actual sides. With `q-1` further good bonds the nontrivial Fourier coefficients acquire `exp(-c(q-1)/beta)`. Plancherel and Cauchy–Schwarz then give the stated `C beta^(3/4) exp(-c(q-1)/beta)` total-variation estimate. No decay assumption on bad-bond transforms is used. This step relies on at least one good bond, which the later `L/8` threshold supplies.

3. **Whole-law entropy and averaging.** The parity-selected temporal bonds form a matching for every temporal-spatial plaquette: neighboring spatial sites have opposite parity, so each such face contains at most one selected link. Given the complement, the pure-gauge conditional density on the selected links consequently factors over bonds. Adding `R` to the predictor costs at most `H_{P'}(R)=o(A)` in conditional mutual information. Conditioning on the short-slab retention event of probability at least `1-eta` preserves the `o(A)` entropy scale (the binary label costs at most `log 2`); this is the same entropy mechanism detailed in the separate short-slab review. Thus (3) follows from its cited whole-exterior estimate under its hypotheses.

   In (4), for each translate `x`, its `d` spatial groups form a subset of the one fixed ordering of all spatial groups. Each group appears in exactly `d` translates. The chain-rule cost when predicting from only the preceding groups in the subset is no greater than the cost when exposing all preceding groups, since the pure-gauge reference is fixed by the exterior. Hence `sum_x D_x <= d o(A)`. Jensen and Pinsker give average TV cost at most `sqrt(d o(A)/(2A))=o(1)`. This is an average outside the norm and does not imply small error for every translate under a noninvariant law.

4. **Bad-bond frequency.** If any incident chord exceeds `delta`, the adjacent temporal plaquette deficit is at least `delta^2/2`, so the number of bad bonds is bounded by a fixed multiple of the temporal-face deficit sum. The short-slab face expectation `O(AL/beta)` therefore gives expected bad count `O(AL/beta)`. Every position has at least `(L-2)/2` selected bonds. Markov's inequality bounds the fraction of translates with fewer than `L/8` good bonds at any one of the fixed `d` positions by `O_d(1/beta)`. On the complement, (2) is exponentially small for the specified `L=ceil(beta(1+log beta)^2)`. The scales are consistent: `Ls -> 0` and `beta^(3/4) exp(-cL/beta) -> 0`.

5. **Restoring the unconditioned law and multiple segments.** For each segment, the estimate is first proved with a slab-retained law. Returning to `P` costs at most `2 eta` in TV. The finite number `n` of segment errors can be summed; no simultaneous intersection of retention events is needed. Earlier replaced segment coordinates can be tensored with fresh independent Haar variables without increasing TV. All unselected links, the spatial slice data `W`, and `R` remain in the exterior sigma-field for that segment, which supports the claimed joint comparison. The admissible start set must avoid the prescribed slices and fit inside the measured segment; its cardinality is a positive fraction because `n` and the number of slices in `W` are fixed and each interval length is at least `epsilon N`.

6. **Vacuum and top-law scope.** For the vacuum, spatial translation invariance makes each summand equal after translating both the products and `W`; the assertion for each prescribed finite set of positions follows. For the top law, only the averaged statement is proved. The finite-entropy mesh variable for `a_b` has entropy `O(log N)=o(A)`. A deterministic minimizing translation exists because the average error tends to zero. Applying the winding-gap law to the resulting sequence of straight curves is allowed by its §1 quantifier (every sequence of curves in its full-measure class with the stated length), with the `1/N` mesh error controlled by its uniform continuity clause. This transfers the arc probability and continuous joint tests, but it does not imply that a fixed original-grid line has the asserted top probability; nor does it transfer the result to auxiliary bent paths.

## Scope and remaining hypotheses

- The proof imports the short-slab whole-exterior KL result, temporal face estimate, gauge-weight collar bounds, pure-gauge second moments/change-of-measure bounds, and winding-gap conclusions. Their analytic proofs are not independently reproved here.
- Finite numerical or program checks, if present in those sources, do not establish cutoff-uniform estimates. No executable test was run for this review.
- Equation (1) gives average-in-translation TV convergence; for a noninvariant top law it permits exceptional translations. It gives neither uniform control on the fixed terminal grid nor independence among spatial products.
- The result does not establish a one-sided singular-value displacement bound, a uniform source ratio, a continuum limit, or completion of C14/C18.

## Commands and material inspected

- `git status --short`
- `git rev-parse HEAD`
- `git log --oneline --decorate -4 -- n1/research/overlap_adjoint_20261205/overlap_straight_grid_dec22.md`
- Read `overlap_straight_grid_dec22.md` at `d29bdb0eaf6fa7c820581963d5a366a1ff945c2a` and `overlap_short_slab_entropy_dec22.md` at `a8c3a2b28e44257ec2f4920fc131b627f34aad5e`.
- Read `overlap_short_slab_technical_review_dec22.md` as a separately attributed input review, `gauge_weight.md` §1 at `b48862a87ad76d1e70707bb647f582671a73238f`, and the pertinent statements in `overlap_winding_gap_dec22.md` and `overlap_winding_law_dec22.md`.
- No tests run; no other files edited by this reviewer.

Signed: OpenAI Codex GPT-6 Luna `/root/straight_verify_dec22`, internal technical AI review under Li Botao, 22 December 2026.
