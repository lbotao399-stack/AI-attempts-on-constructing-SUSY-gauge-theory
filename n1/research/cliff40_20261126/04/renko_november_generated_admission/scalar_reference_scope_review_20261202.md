# Independent AI scope review: same-law scalar projection and small-penalty obstruction

Reviewer: a separate OpenAI Codex AI agent. This is a mathematical AI review, not external human refereeing or Lean verification. Task: Issue #138 / C15, PR #274, supplied current head `27703e60f87b0c81f45105b621154eae2a89afbb`. Existing ownership is unchanged. Review date: 2026-12-02. This review only writes this file and makes no external publication or repository change.

## Materials and review boundary

I read the supplied local copies of `AGENTS-main.md`, `NOVEMBER-CONSTRUCTION-PRIORITY.md`, `COORDINATION.md`, `CONTRIBUTING.md`, and `all_active_incident_score_20261201.md`, then the new `work/multimark_review.md`, `work/actual_obstruction.md`, and `outputs/verify_scalar_reference.py`. In the final integration review I also read the relevant original predictor-support statements in `work/sources/coarse_lift_reference.md` and `work/sources/actual_local_rms_bridge.md`, and reviewed `outputs/scalar_reference_selection_20261202.md`, including its Chinese front, explicit template constant, conditional-expectation decomposition, and finite-strength complex-boost argument.

The imported physical suppliers remain those recorded in the incident-score note: its input `0a5c1507914a5cb185e5987fb022e9cd8f1ad7be`; October `OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`; W5 `a901387556ac578738baa8c5e0c5360bcc865656`; the #208 all-tag comparator at `3cae3ae77c5606b1be91e309bfd443b83778d612`; and November QCD `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`. I checked the use of the imported estimates against their supplied incident-score statement. This review is not a fresh independent audit of every upstream proof at those commits.

## Verdict

The stated finite-volume projection identities and the actual small-penalty obstruction are mathematically consistent. I found no remaining substantive gap in the reviewed new proof, provided its expressly stated pinned physical suppliers are retained. The final extension in `actual_obstruction.md` §7 supports the stronger conclusion that arbitrary elementary-plaquette coefficients fail, not merely one common Wilson coefficient.

The precise actual obstruction is, for a fixed bare stage, `m=W=0`, fixed sufficiently small positive `p`, and the source's selected sharp-energy strengths,

`inf_{k in R^6} E_q (S_b + sum_i k_i y_{F_i})^2 >= t / [144(10 + 2 p K_C/3)]`, where `t=beta p`.

In the projection notation this gives an actual lower bound of order `beta` for the orthogonal floor `F_b-c_b^T C_b^{-1}c_b`. It does not assert divergence of the separate six-face common-coupling incompatibility statistic `c_b^T C_b^{-1}c_b-h_b^2/g_b`.

## Checks of the actual obstruction

1. **Orientation and all six faces.** Each incident plaquette is rebased/inverted to begin with the same positive edge `b`, which preserves its price. Then `X_b price=y_F` and `X_b y_F=u_F`; the reference score has the required sign `-sum_i k_i y_F`. The six faces contain nineteen distinct positive bonds on the chosen periods. Their signed incidence Gram matrix is `3I_6+11^T`.

2. **The rectangle geometry matters.** The specified ten-edge `3 by 2` rectangle puts `b` in the middle of its long side. It shares only positive `b` with each of the six faces. Consequently the two common-force overlap coefficients are `9` and `6`. A corner-based two-cell rectangle would give `8`, so that simpler geometry cannot be substituted without changing the proof. Periods at least eight safely avoid periodic aliases and allow the fixed contractible box used later.

3. **The physical measure is retained.** The new proof integrates all original fine/tag variables and the positive intermediate Pfaffian body. The original posterior and normalized physical kernel remain unchanged. The predictor contribution is bounded, not discarded: its leading scaled errors are `4pK_P` and `4p sqrt(K_PK_C)` for the two summed moments. This is exactly why a fixed small-`p` hypothesis is needed.

4. **Noise expansion and noncommutativity.** The expansion is a smooth finite-link group convolution expansion, not an abelian replacement. With `W=exp(theta n)`, the radial Gamma comparison gives `E r^2<=15/(4t^2)` for `r=1-cos(theta)`. Since `theta^2<=pi^2 r/2`, fourth moments are `O(t^-2)`. Inversion symmetry removes odd terms; the exact one-die integration-by-parts identity gives the covariance `t^-1 I+O(t^-2)`. Taylor expansion along the actual group flow therefore gives `f+(2t)^-1 sum Delta_e f+O_f(t^-2)`, uniformly over all held predictor links. Finite products preserve the claimed volume independence because the function's link support is fixed.

5. **The local flat limit is justified.** Controlling only the two selected loops would be insufficient. The proof explicitly controls every elementary predictor face in a fixed contractible box containing the support. Flat configurations in that box are pure gauges, and a tree gauge plus compactness turns the uniform local face-price bound into convergence towards that subset. Gauge invariance of the Laplacian expression then yields the signed-overlap constant. Its error is multiplied by `1/t`; the proof does not incorrectly claim that the unscaled error is already `O(1/beta)`.

6. **Small penalty and sharp-strength selection.** The constants `K_P,K_C` depend on the fixed stage and all-tag comparator templates, not on `p` or total volume. The nonabelian six-face filling gives `K_C<=36K_P`, so `0<p<=1/(56K_P)` is a sufficient explicit condition. The sharp-energy set is selected with one legal period held fixed on each logarithmic interval. No every-strength or arbitrary preassigned discrete-calendar claim follows. The proof does not establish that a separate November admission supplier allows this small `p`.

7. **First moments and actual loop variances.** For each simple loop, integrating each original independent central die gives exactly `E_q u_A=alpha_t^m E_mu u_A`, including inversely traversed edges. The displayed variance bound `E_q y_A^2 <= [m+2pK_A/3]/t` follows by gauge isotropy. It is not an assertion that different loop variables are independent.

8. **Full six-dimensional elimination.** Set `G=E_q YY^T`, `h=E_q[Y y_C]`, `B_P=4pK_P`, `B_C=4p sqrt(K_PK_C)`. The entrywise latent bounds imply the claimed operator estimate for `tG-(3I+11^T)` and the Euclidean estimate for `th-1`. For `a=G^-1h`, the resolvent identity gives

   `limsup |1^T a-2/3| <= [B_C+(2/3)B_P]/(3-B_P) <= 1/6`,

   `limsup ||a||_1 <= (6+B_C)/(3-B_P) <= 12/5`.

   The constraint `B_P+B_C<=1/2` is essential in both last inequalities. The first fraction decreases and the second increases when substituting `B_C=1/2-B_P`. The proof correctly retains the `o(1)` terms by first taking limsup and then using strict margins to obtain `sum a_i<=7/8` and `||a||_1<=3` eventually.

9. **Final lower-bound constant.** The exact test `psi_6=y_C-a^T Y` is orthogonal to every elementary-plaquette force. Its variance is at most `E_q y_C^2`. When all seven mean prices are at most `1/96`, its Ward pairing has absolute value at least `1/8-4/96=1/12`. Squaring this and dividing by the variance gives the claimed factor `1/144`. This argument permits arbitrary real reference coefficients, depending on strength and volume but not on the target configuration.

## Checks of the projection and selection formulas

The full positive target density implies positive definiteness of the six-face Gram matrix: each face has its own opposite bond, so a linear combination of the six `y_F` cannot vanish identically unless its coefficients vanish. The exact Hilbert projection, common-coupling optimum, coupling bracket, missing-information identity, posterior tangential-mean criterion, and the global feature Gram/pseudoinverse formula all have the correct signs and constants.

For a target-link set `Lambda` containing `b` and every link in the six incident faces, its product-Haar marginal satisfies

`E_q[S_b | V_Lambda] = X_b log q_Lambda`.

Differentiation passes through the compact external-link integral. Since the six Ward tests are measurable with respect to these links, the orthogonal floor splits exactly as

`E_q Var(S_b | V_Lambda) + [E_q (X_b log q_Lambda)^2-c_b^T C_b^-1 c_b]`.

Both terms are nonnegative. This set of coarse target links must not be confused with the distinct native fine/tag source footprint.

For several marks, the necessary-and-sufficient identity refers to the specified weighted aggregate residual. If individual weights approach zero as volume grows, a bounded weighted average alone does not imply a uniform bound for every mark. A single per-face coefficient must be shared at every incident bond; independent local fits do not automatically assemble into a scalar action. Target-dependent fitted coefficients introduce derivative terms and are outside the displayed linear-reference formulas.

The sufficient near-saturation certificate remains an unverified sufficient condition on the actual law. The exact polynomial-Haar and high-frequency examples correctly serve only as abstract controls; they are not samples or counterexamples generated by the source physical law.

## Final integrated report: support constant and finite-strength claim

The front's substitution `K_C=36K_P` gives the displayed denominator `144(10+24pK_P)` and penalty condition `p<=1/(56K_P)` correctly. Its local-information decomposition and its statement that only the sum of the two nonnegative local-information terms has been proved large are accurate.

The conservative explicit template count `M_P=6(2R_*+3L+3)^4`, with `R_*=(J+4)L`, is supported by the actual comparator's statement that each bond comparison rectangle is contained within radius `R_*` of its first coarse root. An elementary loop has its bond origins in an `L`-square; the six incident faces together require at most an additional coordinate span `2L`. Their comparison rectangles and fine fillings therefore fit within the displayed larger lifted coordinate box. The factor six counts geometric positive-axis plaquette orientations. Overlapping comparator rectangles can be replaced by their union before applying max-square bounded by sum of squares. Multiplicity under periodic projection is retained by counting distinct lifted coordinates; no extra multiplicity for overlapping rectangle lists is necessary. I recommended making this coordinate coverage and the meaning of multiplicity explicit in the front; the parent reports adopting that clarification.

Appendix B's separate finite-`t` exclusion of exact equality with a nontrivial nonnegative plaquette exponential family is also correct. Both densities have holomorphic extensions to the product of `SL(2,C)` link groups: the physical compact-predictor integral is uniformly dominated on each compact complex target set. Equality on the compact real form determines the holomorphic extension. The two adjacent, orientation-adjusted commuting boosts give a selected positive-coupling face trace `cosh(2r)`, while all other face trace increments are nonnegative. Therefore the reference logarithm grows at least as a positive multiple of `exp(2r)`. The original finite-`t` kernel bound grows only as `O(exp(r))` in its logarithm. This contradiction is valid for each fixed finite volume and finite coupling vector. The argument does not provide a uniform late-strength gap and requires nonnegative couplings to prevent cancellation, as the report states.

## Actual execution and remaining scope

I independently executed `python -I -B outputs/verify_scalar_reference.py`, then reran the final updated script after the additional matrix controls were added. The final run exited zero and reported:

```text
PASS complete six-face geometry and exact quaternion derivatives: 504
PASS rational projection/decomposition controls: 128
PASS exact Haar/Ward fixture controls: 128
PASS flat-noise algebra controls: 8
PASS six-face obstruction matrix and constant controls: 561
Scope: finite exact controls; no actual q sampling, no Lean replay, no C15 closure.
```

These checks establish exactly the finite calculations executed. The analytic uniform-noise expansion, source concentration input, local-flat argument and subsequence selection remain written mathematical proofs.

The result neither handles arbitrary fixed `p`, references with additional rectangle or larger-loop terms, every preassigned late calendar, nor the complete Majorana mixed-source hull, fixed complex tube, donor admission, all-depth trajectory or C15 closure. It preserves the original positive intermediate scalar measure and makes no replacement of the final signed Berezin normalization.
