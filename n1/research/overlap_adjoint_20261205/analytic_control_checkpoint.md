# Analytic continuation of both regulator routes: proved bounds and score boundary

5 December 2026 (Asia/Shanghai). Human operator: Li Botao. Integration:
ChatGPT GPT-6 Astra Pro, `/root`. Overlap task `overlap-adjoint-20261205`,
Issue #305; Wilson task `cliff40-16`, Issue #150 and existing PR #292.
Scientific starting main: `e845c9e2142ea5f679c229685ccc703efa0a819e`.
The integration baseline includes concurrent PR #356 at
`af483e688aa8d02af447e4aa864f995092bcb720`. Its new mesoscopic results
are preserved; they do not supply a fixed-physical-resolution estimate.

The user's target is an increase in **both** route scores. This packet
does not meet that target. It proves new conditional normalization and
complete-source analytic bounds, while leaving the original gates and
the scores `184/5=36.8` and `1012/25=40.48` unchanged.

## 1. New overlap mechanism: every charge choice with its own normalization

The [complete charge-fiber theorem](charge_fiber_poincare_and_source_control.md)
uses the actual positive first-lift Pfaffian and a Haar-preserving local
charge insertion. Its two-sided conditional odds include the actual
activation exponent

\[
 c_\epsilon e^{-(2\pi^2+\epsilon)\beta}
 \le\frac{p_i}{1-p_i}
 \le C_\epsilon e^{-(9\pi^2/5-\epsilon)\beta}.
\]

The exponential mixed-flip locality estimate controls the interactions
between all insertions. The resulting complete finite-fiber Poincare
inequality holds with constant two under the stated influence threshold;
the stronger fixed-spacing choice supplies that threshold at every
coupling. Optimality of this constant is not asserted.
Every one of the `2^M` charge states is retained.
The bound applies to every even physical terminal source coefficient,
with all contacts and saturated zero-mode coefficients present.

The proof also establishes that these insertions preserve `Q_3` itself,
so the full Schur change has trace norm at most
`156^2 ||Delta D_m||_1`. Its contraction and complete source estimate are

\[
 \|1-Q_3L_m^{-1}Q_3^*\|\le\frac12,
 \qquad
 \left|\frac{I_J}{\operatorname{Pf}(CL_m)}\right|
 \le2^{-6(N/3)^4}
       \left(\frac{b+1}{2b}\right)^{|J|/2}.
\]

The [normalized remainder theorem](charge_fiber_normalized_remainders.md)
then compares two full conditional partition functions through their
single-flip log-weight errors. Its comparison has no separate extensive
numerator/denominator factor. The actual first-lift length truncation
has a single-flip remainder at most `C_epsilon exp(-eta R/2)`, uniformly
in the total volume. With tolerance `epsilon=pi^2/10` and
`beta>=3 log N/pi^2`, its activation/counting factor is exactly

\[
 N^4\exp\left[-\frac{17\pi^2}{10}\frac{3\log N}{\pi^2}\right]
 =N^{-11/10}.
\]

An actual two-loop or three-loop calculation can enter this estimate
through a proved per-flip remainder. The continuum loop coefficients
alone do not prove that remainder. Here the polynomial local-action
truncation supplies an unconditional first-lift example.

It also gives a concrete choice of the truncation length. For `beta>=1`,
enlarge the existing constant to `C_epsilon>=1` and choose

\[
 R=\left\lceil\frac2\eta
            (\log C_\epsilon+4\log\beta)\right\rceil.
\]

Then the proved per-flip error is at most `beta^(-4)`. On the same
influence domain and with `beta>=3 log N/pi^2`, the elementary convexity
inequality `exp(x)-1 <= (e-1)x` for `0<=x<=1` puts the complete conditional
source error below

\[
 2(e-1)C_\epsilon^2 N^{-11/10}\beta^{-4}
       2^{-6(N/3)^4}
       \left(\frac{b+1}{2b}\right)^{|J|/2}.
\]

The length choice was suggested by `/root/source_integrability`; the
displayed deduction uses the reviewed remainder theorem directly. It is
a certified local-action truncation and is not labeled a three-loop
calculation.

The missing normalization is explicitly the same original residual:

\[
 \frac{\int I_J\,d\mu_\beta}{Z_0}
 =\frac{\mathbb E_L[I_J/\operatorname{Pf}(CL_0)]}
        {\mathbb E_L\operatorname{Pf}
          [C(1-Q_3L_0^{-1}Q_3^*)]}.
\]

The new bounds do not lower-bound the denominator or compare separately
reweighted continuous exterior marginals. Microscopic charge-count
ratios do not control neutral near-zero quartets. Thus the required
C14/C18 source estimate and B08.5 full local-output domain remain open.

## 2. New Wilson mechanisms in the existing PR #292

The Wilson continuation lives in the bounded directory
`n1/research/november_b08_ward_sign_20261202/analytic_continuation_20261205/`
on the existing [PR #292](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/292).
Its starting head is `d43738025b4c6b7a4e8691e8e89e557bfacc2a07`.
Its own receipt records the exact scientific file hashes and distinct
internal reviews; those files are not silently imported into this main
overlap contribution.

* The negative-mass auxiliary inverse is built on an entire extended
  connection on the original thermal torus. A side-`R` plaquette cap
  `1/(480R)` gives singular floor `9/20` and the entire boundary-row
  coefficient at most `32(20/21)^r`. The original Grassmann polynomial,
  every source contact and the exact exterior cofactor remain in the
  identity. A fully open flat box has boundary states, so it cannot be
  used in place of this full connection.
* Summing the original four magnetic spinor outputs makes their full
  canonical anticommutation square scalar on the complete Fock space.
  This controls both orders of the entire density connection. The
  complete density derivative, including its cubic terms, obeys a
  same-cut squared-form bound `3136/beta^2` times the original magnetic
  square; the anti-Hermitian connection bound is `256/beta^2`. At the
  unchanged `beta=4 log N`, these are `196/(log N)^2` and
  `16/(log N)^2`.

These calculations do not commute the source connection through either
original thermal arc. The current-state plaquette moment at one cut
does not supply a positive four-dimensional Pfaffian history law. The
complete propagated-current Ward residual and its actual negative sign
are still unpaid. Accordingly no B08.3.3, B08.3.5 or B08.4 credit is
assigned to these bounds.

## 3. Collaboration, validation and acceptance

The three independently tasked agents exchanged the actual source
identities, topological tests and transfer-form constraints while deriving
the new bounds. Their roles are signed in the notes. Authors do not
independently certify their own contributions: the imported source
coefficient bound in the remainder note has its own distinct review.
The reviews are internal AI reviews, not external human refereeing or
formal proof-assistant certification.

The exact finite programs retain every state and source subset in their
declared fixtures. They check the discrete contraction, source contacts,
normalization identities and full-Fock differentiation. They do not
evaluate the interacting physical gauge integral or infer an all-cutoff
limit from a finite fixture. The frozen evidence and actual root replays
are recorded in `analytic_control_receipt.json`.

The literal acceptance statements were retained. Both score files remain
unchanged; merging these bounded research results earns no points. The
next required overlap estimate is the original residual Pfaffian mean
with the same physical sources. The next required Wilson estimate is the
original propagated-current residual on the prescribed common family,
including its finite prefix. Neither is replaced by a source-free,
same-cut or conditionally normalized quantity.

Signed: ChatGPT GPT-6 Astra Pro, `/root`.
