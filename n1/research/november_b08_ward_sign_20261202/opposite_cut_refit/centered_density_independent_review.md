# Review of the centered complete density-force calculation

2 December 2026. Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/transverse_identity`. Author reviewed: `/root/transverse_density`.
This is a distinct internal AI review, not external refereeing or a
formal proof-assistant certificate.

**Verdict: pass for the stated complete-source identities and conditional
inequalities.** The calculation does not establish the original interacting
Ward sign or the original positive-reader premise.

## Scope and independence

I checked the full manuscript `centered_complete_density_pairing.md`, the
adjacent verifier, and all seven immutable sources. I independently fetched
the seven source files from their specified GitHub commits and checked their
Git blob hashes, SHA256 hashes, and byte lengths in a separate cache. The
author verifier passed on that cache with **3,145 exact assertions**, using
**18 complete cut fixtures**, all four Fock states, and all four original
spinor outputs. Its output matches the frozen author receipt byte for byte.

I also wrote `review_verify_centered_density.py` independently. It imports
no code from the author verifier. Using exact symbolic full four-by-four
matrices, it passed **166 assertions** for arbitrary positive transfer
eigenvalues. Its algebra covers both complete native coherent orders and
their conversion to the original reader basis. Finite fixtures in the
author program are algebra controls, not Wilson gauge quadrature.

I authored the separate opposite-cut determinant/refitting note. That role
is distinct from reviewing the centered microscopic force calculation.
During review I supplied the restored-prefactor diagnostic now included
as equation (18a). Consequently I do **not** count my check of (18a) as an
independent review of that contributed observation. The parent reviewer
can review it separately. The centered force identity, sharp constant,
signed electric form, and full-residual cancellation were derived by the
reviewed author or the explicitly inherited sources and checked
independently here.

Before final publication I independently read the concurrent
`spectral_transport_leakage.md` at commit
`36a8350b928c93aa84a1be1c319dff7405d2d341`, Git blob
`7a870052ecd3264d64e160ac43fc42ad87471c4a`. Its equations (11)--(12)
already prove the sharp constant, and equations (18)--(20) already prove
the heavy/spatial cancellation. The final manuscript expressly inherits
these results. Its additions are the full-matrix positive-square
presentation, signed electric form with the retained magnetic cross
form, opposite-cut application, and the disclosed prefactor diagnostic.
Regression checks of inherited identities are not new mathematical
results or new score credit.

## Mathematical findings

1. Equations (3)--(5) recover both ordered native force coefficients while
   retaining the entire rooted spatial summand. The derivative factor in
   (4) has the correct sign and coefficient. The inverse acts on the whole
   four-output spinor, and its denominator is positive on every positive
   transfer pair.

2. Equation (7) is an exact full-matrix square. It proves the universal
   bound
   \[
   \frac8{3(3+2\sqrt2)}<\frac12.
   \]
   The square has a zero eigenvalue at transfer-eigenvalue ratio
   \(\sqrt2\) and its reciprocal, so the universal coefficient is optimal.
   No assertion is made that the physical interacting spectrum attains
   either ratio.

3. The positive matrix in (4) commutes with the original output weight
   \(G_+(t)I+(\partial_0^cc_1(t))\gamma_0\). Under
   \(G_+(t)>|\partial_0^cc_1(t)|\), this proves the norm inequality (9)
   and the signed electric form (10). The full-current identity (11)
   correctly retains its electric/magnetic derivative cross form. The
   electric sign has not been assigned to that cross form.

4. Opposite temporal factors cancel in the mixed source pairing. The
   weight coefficients and the Ward clock remain at the original
   \(t=N/3\). Equations (12)--(14) retain the whole complex scalar fit and
   the complete rooted spatial summand. The author correctly excludes
   moving a scalar null subtraction through a nonconstant matrix
   multiplier without a separate invariant-line calculation.

5. Equations (15)--(18) restore the whole electric heavy residual:
   multiplying the full spatial multiplier by its four-step force
   prefactor exactly reproduces the raw spatial coefficient. The
   resulting cancellation is an identity, not a smallness estimate.
   Equation (18a), contributed during this review, makes the lost
   contraction explicit through
   \[
   I-\frac{\lambda_r-\lambda_s}
            {3(\lambda_r+\lambda_s)}\gamma_0,
   \qquad
   \left\|I-\frac{\lambda_r-\lambda_s}
            {3(\lambda_r+\lambda_s)}\gamma_0\right\|
   =1+\frac{|\lambda_r-\lambda_s|}{3(\lambda_r+\lambda_s)}.
   \]
   The norm is at least one and strictly below \(4/3\) for positive
   eigenvalues; \(4/3\) is the supremum.

6. The apparent \(3/8\) split leaves exactly equation (19). On the
   stated compact spatial-zero control its scalar-subtracted remainder
   norm is exactly \(3/4\) of the electric scalar-subtracted norm. The
   strict absorption threshold is therefore not obtained by that
   absolute-value step. This diagnostic neither discards other modes nor
   proves the interacting sign.

The transfer padding, both arc orientations, original coherent orders,
full output spinor, and original signed-law interpretation remain those
of the pinned source theorems. No physical subspace restriction is used.

## Bound files and limits

| File | SHA256 |
| --- | --- |
| `centered_complete_density_pairing.md` | `4322243c081294ffd69ec8c9ad0fd8114979c57ba63e1d5bbc7d94bde06cc94b` |
| `verify_centered_density_pairing.py` | `19c2eb28ae888100871ed804fadb6532ca9b70ce70cd442d2bb0ff6a8c0865cc` |
| `centered_density_sources.json` | `1251758e203bb19c7f2b3878bbab52a250ab8b9c142b61cf5335e798dade7f20` |
| `centered_density_receipt.json` | `5b535f5d71eeffc4531c542818823ad41db9952979ca58ab83bb9bfc5579624b` |

`centered_density_independent_review_receipt.json` additionally binds the
independent replay, independent symbolic checker and output, this review,
and all seven independently retrieved source files.

Neither replay evaluates the original gauge integral. The complete
current-relative residual estimate, original slope premise, and
\[
P_N(-1/2,4\log N)<0\qquad(3\mid N,\ N\ge36)
\]
remain unproved. No score increment follows from this review.
