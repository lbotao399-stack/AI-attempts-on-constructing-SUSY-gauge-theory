# Original Ward common-zero geometry and strict physical residual certificates

Human operator: Li Botao. Coordinator: ChatGPT, GPT-6 Astra Pro, `/root`.
27 November 2026, America/Los_Angeles. Existing Issue 149, task `cliff40-15`,
original Wilson–Majorana route, PR 166. Exact input:
`df6f09e3ff32dc5a3ad2d36af0fcc7d59beba6c5`.

**Accepted input score: `202/5 = 40.40`. New credit: zero.** The requested
40.45 has not been established. This packet proves two bounded results
for the next actual-tuning calculation. It does not evaluate the complete
`N=36` physical integral or construct the prescribed tuned sequence.

## Complete original-current calculation

The [common-zero proof](tuning/original_ward_common_zero_geometry.md) retains
the original full fields, sources, clovers, thermal signs, independent
integrations and physical partition. The strict physical Wronskian gives

\[
\begin{aligned}
(c_1\partial_0^cc_1-c_2\partial_0^cc_2)\tau_1
 &=c_1P/Z_N^2+(\partial_0^cc_2)\delta,\\
(c_1\partial_0^cc_1-c_2\partial_0^cc_2)\tau_2
 &=c_2P/Z_N^2+(\partial_0^cc_1)\delta.
\end{aligned}
\]

Hence the two pairs generate the same local analytic ideal and have
exactly the same common minimum vanishing order. In particular,

\[
P=\widehat\delta=0\quad\Longleftrightarrow\quad\tau_1=\tau_2=0,
\qquad
A=2-\frac{c_1\partial_0^cc_1-c_2\partial_0^cc_2}{\delta}.
\]

Every determinant zero is a genuine mixing pole. The proof classifies all
mass-removable and mass-pole cases, preserves legitimate nearby residual
witnesses, gives computable inverse inequalities, and bounds the total
common real-cap minimum multiplicity by `6N^4-N/3`.

## Exact scalar search at the prescribed coupling

The [scalar certificate](tuning/original_scalar_residual_certificate.md)
reduces the original physical residual to

\[
\widehat\delta\ne0,\quad N|\mathfrak m_{\rm original}|<\eta
\quad\Longleftrightarrow\quad
P^2-(\eta/N)^2\widehat\delta^{\,2}<0.
\]

It gives complete raw-amplitude, independent-product and squared-expression
error bounds; rational enclosures of the exact `4 log N` coupling; and a
dyadic mass search. The search terminates if and only if the supplied
strict target has an actual witness. The witness-existence quantifier,
and any effective schedule needed for a tuned sequence, remain unproved.

This is a useful scalar implementation of the prior conditional search
principle, not an additional completed B08.3 clause.

## Verification and attribution

The common-zero proof is authored by `/root/current_conditioning_audit`;
its distinct [analytic review](tuning/common_zero_analytic_review.md) is by
`/root/current_strictness_audit`. The scalar proof is authored by `/root`;
its distinct [analytic review](tuning/scalar_analytic_review.md) is by
`/root/current_conditioning_audit`. The separate
[acceptance review](scope/tuning_scope_novelty_review.md) is by
`/root/current_acceptance_audit`. Contributed suggestions are disclosed,
including the separately checked common-multiplicity corollary. These
are internal AI reviews, not external human refereeing or formal proofs.

From the repository root, execute:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_actual_tuning_20261128/tuning/verify_original_ward_common_zero_geometry.py --check
python3 -I -B n1/research/cliff40_20261126/15/b08_actual_tuning_20261128/tuning/verify_original_scalar_residual_certificate.py
python3 -I -B n1/milestones/manage.py check
python3 -I -B coordination/manage.py check
python3 -I -B coordination/test_manage.py
```

The two new verifiers pass **12 + 14 = 26 declared grouped exact checks**.
The scalar verifier includes 4096 independent error corners within one
declared group. Source pins and repeated reviewer replays are not added
again to the primary count. The geometry verifier uses SymPy; the scalar
verifier uses only Python's standard library. Both explicitly label
their auxiliary fixtures. The unchanged consistency suite has 18 tests.

[Verification manifest](verification_manifest.json) records the actual
commands, digests and unchanged assessment provenance.
[Scope inventory](scope/next_tuning_scope.md) identifies the current
acceptance, existing suppliers and all remaining atomic gates.
[Research outcomes](scope/research_outcomes.md) preserves the unsuccessful
sign, response-nonvanishing, ordered-limit and quotient-minimum routes.

The remaining target is an actual complete original numerator zero or a
strict physical residual witness for every sufficiently large admitted
cutoff at the prescribed coupling, with the original mass-limit condition.
B08.3–B08.5 remain open. General theta remains unassessed.
