# Actual nested Wilson blocking: a local source relay to logarithmically growing depth

Follow-up to the bounded spin-seam calibration input in Issue #16 and to the November gauge–Majorana RG program. Actual original Wilson–Majorana action and hard ordered-product Haar block, main 2bc49aaff6fcbe8e9540c05a3938772989327073. This is an integrated finite-volume theorem on a strict depth window. Its corner coisometry and scalar contact do not match W-Oct #157's centered averages and full contact, or the smooth tagged October gauge kernels. No cross-history C17 inference.

## 1. The actual recursion, with all fermion degrees

Let \(\mathcal B_j\) denote one original exact Haar–Berezin block, including the outgoing normalized kernel. For any original external source polynomial, let \(\rho_j(\eta;\chi_j,U_j)\) be its *actual integrated* density after \(j\) blocks; \(\rho_j(0)\) means turn off external sources, with all retained variables still present. Wherever the scalar body of \(\rho_j(0)\) is nonzero, define the full exterior-algebra ratio \(R_j=\rho_j(\eta)/\rho_j(0)\). The exact relay is
\[
 R_{j+1}=
 \frac{\mathcal B_j[\rho_j(0)R_j]}
      {\mathcal B_j[\rho_j(0)]}.
\]
This is a ratio of two complete integrations, not an average of fixed-link Gaussian ratios and not an inference from truncated \(R_j\) jets. The full source signs and coefficients are those of the original order.

For \(b=3^j\mid N\), the nested gauge map consists of the original ordered length-\(b\) edge products. Their finest-line paths have distinct selected last links. Compact Haar disintegration integrates the same gauge fibers whether intermediate coarse links are integrated in succession or all forced products are imposed together: solve one distinct selected last link per prescribed \(b\)-edge and use Haar probability invariance. At fixed fine links, the recipient's exact_blocking.md §§3–5, (8)–(10), compose all normalized intermediate Berezin kernels. The resulting kernel has mean \(b^{-1/2}Q_b\lambda\) and covariance \(c_b C^{-1}\), where \(c_b=(1-b^{-1})/2\), and keeps its normalization \(c_b^{6V_b}\). Fubini uses compact Haar and the finite exterior algebra. Thus the exact, fully gauge-integrated density at depth \(j\) is the *single* integral of this collapsed kernel over that actual depth-\(b\) fine fiber. This identity includes the intermediate gauge-generated high Grassmann interactions in \(\rho_j\); it does not assume or reimpose a quadratic effective action.

## 2. A uniform all-link gap with explicit depth loss

Each row of \(Q_b\) has all \(b^4\) fine sites with coefficient \(b^{-2}\), unitary ordered transports inside its cell, and \(Q_bQ_b^\sharp=I\). The composed fine path length is at most \(J=8(1+3+\cdots+3^{j-1})=4(b-1)\). Corner digits are 0, 1, 2, so concatenated paths are coordinatewise monotone: each fine edge occurs at most once per path, hence at most \(b^4\) times over a cell. Centered October digits are signed and lack this improvement. The variance about the transported cell mean is no greater than the sum of squared deviations from the root value. Telescoping each path and Cauchy–Schwarz give
\[
 \|\lambda\|^2-\|Q_b\lambda\|^2
 \le Jb^4 \sum_\mu\|(T_\mu-I)\lambda\|^2 .
\]
The exact Gaussian from the collapsed kernel is \(L_b=D_W+2Q_b^\sharp Q_b/(b-1)\). Hence for \(b\ge3\), \(|m|\le \min\{1/2592,1/(16b^5)\}\), and arbitrary compact links,
\[
 \operatorname{Re}L_b\ge
 mI+\frac{1}{8(b-1)b^4}I\ge \frac{1}{16b^5}I .
\]
Here \(2/(b-1)\) dominates the variance prefactor. Write \(M_b=16b^5\), \(\rho_b=1/(1024M_b)\), \(\lambda_b=1/(512M_b)\). The same pointwise chart and Schur argument as in the original gap proof holds: \(Q_b^\sharp Q_b\) has endpoint range at most \(4(b-1)\), its path products use at most \(8(b-1)\) links, and \(2/(b-1)\) cancels this growing length in its first-moment bound. For simultaneous complex link norm at most \(\rho\le\rho_b\),
\[
 \|L_b(z)-L_b(0)\|
 \le 8(e^{2\rho}-1)+\frac{2}{b-1}(e^{16(b-1)\rho}-1)
 \le96\rho .
\]
Conjugation by any Lipschitz exponential weight \(e^{\lambda_b f}\) costs at most \(16(e^{\lambda_b}-1)+\frac{4}{b-1}(e^{4(b-1)\lambda_b}-1)\le64\lambda_b\). Therefore the same \(4M_b e^{-\lambda_b d}\) inverse bound holds, also for the homotopy from the identity. The normalized oriented fine Pfaffian is positive at every real fiber point by Majorana skewness and \(\gamma_5\)-Hermiticity, so the *actual* vacuum body \(\rho_j(0;0,U_j)\) is strictly positive for **every** real coarse link configuration in this depth window. No unpinned physical Pfaffian is divided by.

The exact retained exponent uses \(D_b'=c_b^{-1}I-a_b^2Q_bG_bQ_b^\sharp\) and mean \(a_bG_bQ_b^\sharp\chi_b\), with \(a_b=c_b^{-1}b^{-1/2}\), \(c_b^{-1}\le3\) and \(a_b^2\le3\). These constants fit the preceding one-block local quotient estimates. No estimate grows by multiplying perturbations across intermediate pinned theories: only the one collapsed Gaussian with its exact outgoing density is used.

## 3. The quantitative relay and its first missing all-depth estimate

Move seams by any multiple of \(b\), preserving the internal forest in every final cell and the common local spin frame. A trace root admits a cell-face seam at distance \(R_*=\lfloor N/2\rfloor-b-2\); for a source patch containing the needed cells subtract its fine radius \(r\). The relative Pfaffian and local inverse bounds are the one-block formulas with \(M_b,\lambda_b,R_*, R=R_*-r\). The Haar-fiber logarithmic gauge chart radius is \(\min(\rho_b,[8V(1152M_b+384g^{-2}+1)]^{-1})\), and fixed-order gauge and local retained/source jets inherit the same finite nilpotent-quotient bounds. Hence on \(\beta=4\log N\), \(-b_0/\beta\le m\le0\), and \(b^5\le \beta/(16 b_0)\), each fixed local jet (or a polynomially bounded sum with fixed degree and a common local spin frame) differs between spin placements by \(N^{O(1)}e^{-cN/\log N}\), for \(r=o(N)\). For the actual arrow \(j\to j+1\), impose the bound at \(3b\). Along \(N=3^n\) its number of consecutive stages grows as \((\log_3\log N)/5+O(1)\). This growth is **not** asserted for periods divisible only by one factor of three.

Beyond that window, the all-field accretive bound from this original operator can no longer absorb the negative bare mass. To continue the recursion one must control the actual carried exterior density and same-law normalization in source-inclusive norms, not replace \(L_b\) with a positive matrix without its exact compensator. In particular no induction from the fixed local jets alone is valid: with two intermediate Grassmann generators \(\theta_1,\theta_2\), a marked density term \(\eta_1\eta_2\theta_1\theta_2\) has zero retained-degree-zero marked jet but contributes a nonzero \(\eta_1\eta_2\) coefficient after the next Gaussian Berezin integral. Arbitrarily high retained degrees give the same obstruction to any bounded-order truncation. The required next estimate is a norm on the *complete same-history* marked/unmarked density ratio and its transported source coefficients that is stable under the original \(\mathcal B_j\) when the bare \(b^{-5}\) positivity budget is exhausted. No terminal spin comparison, critical mass, E07 or C14/C17 score is awarded.

## Separate review and replay

The ChatGPT continuum lane independently verified the exact Haar and scalar covariance composition, identified the shorter monotone-forest variance bound, and checked the simultaneous j and j+1 depth restriction. The root replayed the exact geometry/algebra code: `node verify_nested.js` and `node verify_one_block.js`. For the underlying quotient estimate see [the actual first block](one_block.md). This work has no Lean or full signed terminal claim.

## Separate tagged October comparison

[The fixed-depth tagged spin-tail theorem](october_spin_tail.md) works on the same independently sampled compact history and keeps the full source coefficients on each fixed patch. This is not the stage30 monotone-forest result above. [The centered reference guard](october_reference_guard.md) gives a sharper deterministic compatible-path gap and an explicit flat-history zero mode when independently sampled intermediate links are substituted. Neither supplies a uniform-depth tagged history.

[Scalar W5 margin](october_scalar_margin.md) pays the spin-dependent reference determinant and permits curvature-restricted terminal **gauge** averaging on the same actual pinned law. The terminal Majorana integral remains unperformed.

## Reviewed continuation: the native gap power and a curvature-controlled improvement

At input `959d2f934e23b7d6f068c6b246a52325e4cc9261`, the
[original-field construction](coherent_gap_sharpness.md) gives the exact
trial-vector real quotient `m+2 sin^2(pi/b)/b^3` and full zero-mass norm
`2 sin(pi/b)/b^(3/2)`. It uses the actual hierarchical corner paths,
hard coarse products and antiperiodic thermal seam. The all-field
`b^-5` accretivity power is therefore sharp. On `b=N=3^j>=81` its total
fundamental Wilson energy is at most `3 pi^2/N`; a small total-action
cutoff alone cannot supply a square-scale accretive gap.

The [curvature estimate](coherent_curvature_gap.md) proves
`Re L_b >= (m+1/(4b^2)) I` when every internal adjoint plaquette has
operator chord at most `1/(18b^2)`. On the additional mass range
`|m|<=1/(8b^2)`, this gives `||L_b^-1||<=8b^2` with the inherited
complex chart, complete source Gaussian and exponential inverse bound.
No source, field degree, pin coefficient or kernel normalization is
changed. The missing step is a full same-law bound for the complement
of that curvature event on the actual physical trajectory.

Human operator: Li Botao. Authors: OpenAI ChatGPT GPT-6 Astra Pro
`/root/rg_research` (sharpness) and `/root` (curvature).
[Separate internal AI review](coherent_gap_scope_review.md) by
`/root/acceptance_audit`; this is not external human refereeing or a
Lean proof. The [verification receipt](coherent_gap_verification.json)
records the root's actual replays and the reviewed scientific files.
The source hashes refer to the unchanged input, including its README.

From this directory run `python3 -I -B verify_sharp_native_accretivity.py
--json` and `python3 -I -B verify_curvature_gap.py`. To audit the four
original Git blobs as well, add `--source-root /path/to/input-checkout`
to the first command, using a checkout of
`959d2f934e23b7d6f068c6b246a52325e4cc9261`.
The finite replays cover the literal native paths at `b=3,9`, their
cyclotomic mean cancellations, all six plaquette orientations and the
thermal seam; a noncommuting rational SU(2) field independently checks
the curvature comparisons. The all-size claims come from the analytic
proofs. No B08/C14/C17/C18 gate closes and the reviewed score remains
`1012/25 = 40.48`.


## Reviewed continuation: at most twelve low modes per original cell

[The all-field Neumann theorem](cell_low_modes_and_exact_elimination.md)
proves that at most three adjoint-color kinetic eigenvalues per native
cell lie below or at `1/(8b^2)`. With every spin retained this is at most
twelve modes. The original high compression is invertible with norm at
most `32b^2` on `|m|<=1/(32b^2)`, intersected with the original mass cap.
The exact oriented Schur border keeps the low modes, all original source
rows, generated contacts, original coarse Gaussian and signed low factor.
No positive lift is used in this reduction.

A quantitative test of the original `Q_b` on these low modes identifies
the missing overlap margin. The earlier thin-line field forces that
margin to deteriorate with block size. The low-mode count by itself does
not control the signed low Schur matrix, and the rank-changing projection
requires additional regularity work before use as an integrated iteration.

Operator Li Botao; ChatGPT GPT-6 Astra Pro `/root/rg_research`, with the
explicit rank criterion supplied by `/root`. The [distinct internal AI
review](cell_low_modes_independent_review.md) and [root verification](cell_low_modes_verification.json)
bind the final proof, seven source hashes and exact finite replay. Run
`python3 -I -B verify_cell_low_modes.py --json`. These results preserve all
physical fields and normalization. Reviewed score stays `40.48`; C14/C17
and the actual signed normalization remain open.


## Reviewed continuation: an analytic reference and complete coarse-volume compensator

[The analytic cell-heat construction](analytic_heat_lift_complete_sources.md)
uses the same native Neumann operator to define an analytic positive
reference, with exact subtraction in a finite Grassmann compensator.
The real reference inverse is bounded by `64b^2` on
`|m|<=min(1/2592,1/(32b^2))`. For every `2r` original source rows, the
complete bound is the reference Pfaffian times `(64b^2)^r`, the exact
row Gram volume, and `exp(28V_b)`, with `V_b=(N/b)^4`. On the common
complex chart of radius `1/(65536b^2)`, the inverse and compensator
prices are `128b^2` and `exp(64V_b)`. The original coarse Gaussian,
scalar kernel factor, source contacts, saturation and all degrees remain.
Unlike the preceding sharp projection, this identity is on the original
fixed fine module and has no spectral rank jump.

The next required estimate is still the complete **normalized original**
carried density after the remaining gauge and Majorana integrations and
vacuum subtraction, on the same tuned trajectory. A coarse-volume
absolute envelope is not a bound on the original signed denominator;
no cancellation or all-depth induction is inferred from it.

Operator Li Botao; ChatGPT GPT-6 Astra Pro `/root/rg_research`, with the
heat-lift strategy supplied by `/root`. [Distinct internal AI review](analytic_heat_lift_independent_review.md)
and [root verification](analytic_heat_lift_verification.json) bind the
final proof and exact replay, which includes singular saturation, a
negative original vacuum and complex source coefficients. Run
`python3 -I -B verify_analytic_heat_lift.py --json`; the imported
`verify_cell_low_modes.py` and seven-source manifest remain in this
directory. No unrestricted physical integral, Lean proof or new scientific
credit is claimed. The reviewed Wilson score remains `40.48`, below
the requested `51`; all existing acceptance criteria are unchanged.
