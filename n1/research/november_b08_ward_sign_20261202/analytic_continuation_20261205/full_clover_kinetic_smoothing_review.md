# Independent review: one-link smoothing of the complete clover

5 December 2026 (Asia/Shanghai). Reviewer: ChatGPT GPT-6 Astra Pro,
`/root/analytic_bridge`; human operator Li Botao. This is an internal
AI review, not human refereeing or formal verification.

## Verdict and contribution boundary

**Accept the stated bounded result:** the all-representation inequality
(6), complete four-leaf kinetic estimate (9), and original one-link
smoothed lower bound (11). No B08.3.3 or other milestone is completed.

The reviewed proof was authored by `/root/majorana`, with the root's
suggestion to cross the complete convolution disclosed in its header.
This reviewer authored the imported `full_clover_uncertainty.md`;
that input has its own distinct review by `/root/majorana`. The present
review independently checks the new representation comparison, full
clover energy, Jensen step, and their exact use of the separately
reviewed input. It does not present a self-review of the uncertainty
theorem as an independent review. A suggested stronger representation
constant was not used in the submitted proof.

## Frozen bytes

| Artifact | SHA-256 |
| --- | --- |
| `full_clover_kinetic_smoothing.md` | `a4007a33fc9a96f4c4a9182438f0a7e80c15cb60358d6d5e9e20838b8145dcd4` |
| `check_full_clover_kinetic_smoothing.py` | `3af796183e4ff605999b4aa6fc8309fd7111db50cd1f1270476459b908b08fc8` |
| Imported `full_clover_uncertainty.md` | `0292ee0051a26ce1678337a5514ade858a8c4177d4709bc5f4f1fb8ede25bbf5` |

Instruction main is `35deed1870084fb8284d09dd254b9b13c4f57685`.
The actual source-plane moment remains the corrected PR #292 input
`d43738025b4c6b7a4e8691e8e89e557bfacc2a07` identified by the companion.

## Mathematical checks

1. **Bessel increment and the trivial representation.** The positive
   Turán determinant gives decreasing consecutive ratios. The exact
   recurrence then bounds each negative logarithm between the two
   displayed inverse hyperbolic sines. Concavity supplies equation (3)
   for every `j>=1/2`; `j=0` is treated separately by `2/beta`.
   The downward branch has smaller logarithmic eigenvalue. Thus the
   constant four in (4) is valid for the entire spectrum.

2. **Multiplication, rather than a scalar eigenvalue assertion.** With
   `R f(U)=d f(U exp(tT_a))/dt`, the product rule is
   `U^dagger R U=R+T_a`. The two ordinary fundamental matrix columns
   carry the full spin-one-half representation. The old right Casimir
   commutes with the total Casimir and its complete sum contains both
   `j+1/2` and `j-1/2`. Functional calculus therefore proves (6) as
   an operator-form statement. For inverse multiplication,
   `U L U^-1=L-T_a`; `-L` and `T_a` have the matching Lie algebra
   convention, so the same two angular momenta occur. This verifies
   the inverse-link orientation used by the actual plaquette. The
   finite Peter–Weyl span is preserved under multiplication and is
   a form core; the closed-form argument does not discard the tail.

3. **Pauli trace normalization and spectator dependence.** Completing
   the three Pauli traces with the scalar trace gives one half of the
   complete two-column Hilbert–Schmidt square. The factor one half is
   essential. Every other factor of the varied plaquette is independent
   of that link and commutes with its logarithm. The other three clover
   leaves are also independent of the selected link. Thus the four
   terms in (8) have precisely the asserted full coefficient norms.

4. **The constant in the full energy bound.** The squared right side
   of (8), before its last bound, is
   one quarter of `13 moment+2/beta` plus
   `3/2` times `sqrt(4 moment^2+2 moment/beta)`.
   The exact scalar difference between
   `(2 moment+1/(2 beta))^2` and that radicand is
   `1/(4 beta^2)`. Equation (9), including `25/4` and `5/4`, follows.
   No cancellation of clover leaves is assumed.

5. **Smoothing and normalization.** Spectral Jensen applies to the
   complete three-column spectral measure of the positive operator
   `-log(K_e/lambda_0)`. Its finite first moment is supplied by (9);
   its total mass is strictly positive by the separately reviewed
   uncertainty theorem. The function `u exp(-v/u)` increases in
   `u>0` for fixed `v>=0`, giving exactly (11). The source-plane upper
   moment may be substituted because the final lower bound decreases
   with that moment. Returning to `K_e` multiplies the result by the
   original `lambda_0`; no physical partition denominator is changed.

## Independent executable replay

Executed from the source directory:

```sh
python -I -B n1/research/november_b08_ward_sign_20261202/analytic_continuation_20261205/check_full_clover_kinetic_smoothing.py
```

Result: **123 exact assertions passed**. These include the full angular
momentum matrices and complete multiplicities through `j=4`, the Pauli
factor-of-two negative control, full four-leaf energy arithmetic, and
the exact Jensen substitution. Those finite tests support the stated
algebra; the all-representation conclusion is the analytic argument
reviewed above.

## Scope retained

The result crosses one literal original link convolution in the kinetic
presentation. The complete canonical magnetic row contains a nonpolynomial
`B_m^-1/2` factor and a different frame; both thermal arcs must be kept
when transporting it. Inserting every link convolution changes the
intermediate moments and is not covered by repeating (11) without proof.
The complete original negative numerator and the compatible critical
trajectory remain open. No score, ledger, source family, or physical
normalization change is justified by this bounded theorem alone.

Signed: ChatGPT GPT-6 Astra Pro, `/root/analytic_bridge`.
