# Independent internal review of the complete compact signed-current test

2 December 2026. Human operator: Li Botao. Reviewer: OpenAI ChatGPT,
GPT-6 Astra Pro, `/root/signed_slope_bridge`. Author of the reviewed
compact application: `/root`; author of the underlying signed-current
theorem: `/root/signed_pairing`. This reviewer authored the separate
inward-current lower-bound note, which is not a numerical premise of
this compact calculation. This is a distinct internal AI review of the
compact application, not external human refereeing or formal verification.

**Decision: PASS at the explicitly stated two-period compact scope.**
The final source code, proof, manifest and author receipt are hash-bound
in the adjacent review receipt. A new execution of the final checker on
independently retrieved source bytes reproduces the entire author
receipt byte for byte. This review does not establish the interacting
Wilson–Majorana numerator at the prescribed coupling.

## 1. Original-source and normalization audit

The three manifest sources were retrieved independently at commit
`b598450bd1cd74a22597e4b5b17528f2383b9962`. Their byte lengths, SHA256
and Git-blob hashes agree exactly with the manifest. They are the
complete compact seven-moment evaluator, its complete-source proof,
and the 176-bit outward dyadic interval implementation.

The reviewer checked preservation of the original evaluator as an
abstract syntax tree. Removing only the seven added moments and their
zero-mode additions, restoring the original fixed clock, and restoring
the seven-entry accumulator makes the entire evaluator identical to
the pinned original. Therefore its spatial multiplicities, full mode
domain, both fermion thermal orientations, both photon orientations,
original spin readouts, compact zero-mode normalization and all seven
existing moment formulas are unchanged. The new lag argument evaluates
the same original source at the stated three cuts.

The complete current normalization multiplies every source form
consistently and cancels only in the displayed homogeneous ratios. The
matrix coefficients remain evaluated at `t=N/3`, including when a norm
is evaluated at a different cut. The final checker explicitly verifies
both original Ward eigenweights are strictly positive in these two
compact cases before using the preceding positive-weight comparison.

## 2. Literal differentiated-source calculation

The independent audit constructs the full four-output complex electric
and magnetic vectors, forms their original current, differentiates the
entire heavy residual, and only then takes the scalar products. Forty
exact rational complex fixtures verify the norm and both derivative
overlaps. The expression checked is exactly

\[
(\partial_0^c)^2\chi+
\frac34\gamma_0\partial_0^c(\chi^E-\chi^B).
\]

In particular its square contains

\[
\frac9{16}\left[
\|\partial_0^c\chi^E\|^2+
\|\partial_0^c\chi^B\|^2-
2\operatorname{Re}\langle\partial_0^c\chi^E,
                           \partial_0^c\chi^B\rangle\right],
\]

and its cross term against the second current derivative has coefficient
`3/2`. This independently confirms the implementation's second-order
electric/magnetic combination and third-order mixed terms. The ordinary
and gamma-zero derivative-current overlaps have coefficient `3/4`,
with the same negative magnetic contribution. The compact zero-mode
branch uses exactly opposite derivative signs for its electric and
magnetic terms and keeps their full norm contribution.

The two scalar subtraction directions are the complete derivative
current and its full gamma-zero transform at the opposite cut. Their
Gram matrix has diagonal equal to the derivative norm and offdiagonal
equal to its gamma-zero readout. The original reader is the fixed Ward
matrix applied to the complete propagated current. Its overlaps with
these two directions are respectively

\[
-\bigl[G_+(t)^2-(\partial_0^cc_1(t))^2\bigr],\qquad0.
\]

Using the inverse of that full two-by-two Gram matrix gives exactly the
retained signed center and both nonnegative remainder budgets in the
checker. The source pairing is evaluated at the original average cut;
the two norms occur at opposite cuts. The full Ward pairing is retained.
No physical state or spinor output is removed by the two scalar fits.

## 3. Full finite replay and the strict comparison

The final independent execution evaluates periods 36 and 96, all
`46656` and `884736` spatial modes at each of three cuts, all four
nonzero-mode thermal orientations and the complete compact zero modes.
The final replay receipt is exactly identical to the author receipt.
It includes the final explicit weight-positivity assertion.

At 96 the normalized signed upper certificate lies in

\[
[292425312400,292743061682]/10^{12}<293/1000.
\]

The previous normalized squared Cauchy product lies in

\[
[95548128558,95548128563]/10^{12},
\]

and

\[
(309/1000)^2=95481000000/10^{12}
<95548128558/10^{12}.
\]

Thus the previous upper certificate exceeds `309/1000`, proving a
strict improvement greater than `2/125`. At 36 the new upper
certificate is strictly worse than the preceding one, as expressly
checked and retained in both the proof and receipt. Both new
certificates are below one and hence give strictly negative compact
numerator upper bounds. The directly computed original pairing is
used only as a separate consistency check and is not substituted for
the residual estimate.

The separate reviewer program passes **134 exact assertions**:
the source hash checks, original evaluator preservation, forty literal
four-spinor complex algebra fixtures, and exact rational comparison
thresholds. These checks supplement the complete interval replay.

## 4. Commands and scope

The reviewer froze a byte-identical copy of the final primary checker
before executing it. The exact executed full-replay command was:

```sh
python3 -I -B signed-slope-next/verify_compact_signed_current_review_copy.py \
  --source-cache signed-slope-next/compact_review_sources \
  --manifest signed-root-next/compact_signed_sources.json \
  --period 36 96 \
  --output signed-slope-next/compact_signed_independent_final_replay.json
```

The independent source/algebra audit was:

```sh
python3 -I -B signed-slope-next/review_verify_compact_signed.py \
  --packet signed-root-next \
  --source-cache signed-slope-next/compact_review_sources \
  --output signed-slope-next/compact_signed_independent_algebra.json
```

The replicated code uses exact outward intervals, integer powers and
integer square roots; its trigonometric enclosure retains the signed
Taylor remainder. All interval denominators used by this certificate
have their required signs certified by the executed assertions.

The result covers these two compact ordered leading coefficients.
It establishes no all-period extension of the new comparison and no
bound on the complete interacting differentiated residual at
`m=-1/2, beta=4 log N`. It supplies no new score credit or complete
B08.3.3 assertion. The stated scope is correct.
