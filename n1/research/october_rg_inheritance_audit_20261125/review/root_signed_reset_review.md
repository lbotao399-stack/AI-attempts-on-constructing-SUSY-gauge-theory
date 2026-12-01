# Independent mathematical review: signed reset transfer

25 November 2026. Issue #110, task `october-rg-inheritance-audit`.
Human operator: Li Botao. Author of the reviewed note: ChatGPT,
GPT-6 Astra Pro, root agent. Reviewer: ChatGPT, GPT-6 Astra Pro,
`upstream_audit` agent. This is a separate internal AI review, not an
external referee's report.

Reviewed file: `signed_reset_transfer.md`.
Reviewed snapshot SHA-256: `051734987fb514c568c4c617607f04b6ebd8a40bf91506137a4516c0fbe9e923`.
Pinned upstream: `3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

## Verdict

The conditional calculation (3)--(9), its normalization, and all four
finite negative controls are correct. They prove no physical calibration
positivity, interacting trajectory, or uniform full-source bound. The
note explicitly retains those limitations. The minor wording correction
was applied and checked in this final reviewed snapshot. Verdict: **PASS
within the explicitly conditional and auxiliary scope**.

## Explicit checks

1. **Positivity is pointwise at both actual calibration fields.** Equation
   (3) gives `H/H_abs = 1 - 2 H_-/H_abs`. Under (4) this is at least
   `1-2r > 0` at both fields. This implication uses `H_abs > 0` at each
   field and the bound on its local negative fraction, not the sign of
   the integrated partition. The logarithms in (5) are therefore defined.

2. **The contrast bound has no spurious factor of two.** Both log terms
   belong to the same interval `[log(1-2r),0]`. The largest difference
   between two numbers in that interval is `-log(1-2r)`. Adding their
   separate absolute upper bounds would be a valid but weaker bound;
   equation (6) correctly uses their common range. The integral and
   derivative bound in (7) are correct.

3. **The factor of two in equation (9) is required.** The residual for
   `H` differs from the residual for `H_abs` only by its constant
   contrast term, because the template, base and full dial dependence
   are the same. At the admitted root `d_abs` the former residual is
   exactly `contrast(H_abs,V)-contrast(H,V)`. `Response.inverse` then
   yields equation (8). Upstream `Income.paidResponse`, in
   `YM/UVNext/COUPLING_RESET/Advance.lean`, declares its response margin
   to be `A.leg V / 2`. Consequently, in the note's existing notation,

   \[
   |d-d_{\rm abs}|
   \le\frac{-\log(1-2r)}{\mu}
   =\frac{-\log(1-2r)}{A.\operatorname{leg}(V)/2}
   =\frac{-2\log(1-2r)}{A.\operatorname{leg}(V)}.
   \]

   The source's positive margin ensures `A.leg(V)>0`. Both roots must
   lie in the same admitted interval. Their existence and the complete
   `Remainder` are not proved by this comparison. To produce `Income`
   on a curve, these conditions and the necessary continuity bounds
   must hold throughout that curve.

4. **The exact negative controls are valid.** The two-point kernel has
   row mean one and strictly positive entries. Its pushed values are
   `(-1/2,5/2)`, its total integral is one, and its integrated absolute
   value is `3/2 <= 2`. The three-point shape mismatch is `1/2` at zero
   residual. For the product example the signed integral is one and
   the total variation is `2^v`, attained by the bounded sign observable.
   The two-coordinate Pfaffian and its empty complementary minor give
   respectively `m` and one without changing the physical orientation.
   None of these finite examples is represented as a physical Wilson
   counterexample.

5. **The physical normalization and scope are consistent.** The literal
   upstream Wilson action and the private pinned action imply
   `S_W=4E` and `beta=4/g_a^2`; see `source_contracts.md` and the four
   input receipts in `source_audit.json`. The pure slope
   `11/(3*pi^2)` and the Majorana one-loop coefficient `3/pi^2` therefore
   use the same Wilson coefficient. The calculation does not transfer
   the pure `Starter.raw` or `Relays.drift` to the changed measure.
   The existing backward mass note supplies the formulas cited in (15)
   and explicitly assumes the interacting bounds it would need.

## Resolved wording and independent executable check

Calling (7) a "sharper nonuniform estimate" suggests it always improves
(6), which it does not. If the two ratios are `0` and `r`, its upper
bound is `2r/(1-2r)`; for positive `r` this exceeds `-log(1-2r)`.
The author changed this to **"a difference-sensitive estimate"**. The
equations are unchanged, and the correction has been verified.

The SignedKernel result cited after (2) is already Banach-valued. The
author corrected its description accordingly. This exact one-line
change from the previously reviewed snapshot was checked by reverting
that phrase in memory and comparing the previous complete file hash.

I independently read the complete `verify_signed_reset.py` and reran it
with a temporary output. It passed and reproduced the committed-candidate
`signed_reset_certificate.json` exactly: 1,377 rational Markov cases,
1,089 nonlinear root pairs, 11 product-source laws and 17 Pfaffian mass
values. Fraction arithmetic is exact. The log bound is justified by the
written monotonicity proof, while the executable checks positive rational
ratios before applying monotonicity; it does not claim to mechanize real
logarithms. The snapshot hashes and exit status are in
[signed_reset_recheck.json](signed_reset_recheck.json).

## Review boundary

This review checks the displayed scalar mathematics against the exact
upstream definitions and separately checks the finite controls by direct
arithmetic. It is not a Lean formalization of equations (3)--(9), a proof
of the actual Wilson--Majorana sign estimate, or a review of the complete
one-loop and critical-mass constructions. No milestone credit is
requested.
