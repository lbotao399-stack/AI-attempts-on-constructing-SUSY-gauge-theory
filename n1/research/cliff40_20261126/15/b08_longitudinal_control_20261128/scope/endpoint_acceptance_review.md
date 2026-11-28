# Distinct scope review of the unchanged B08.3 acceptance

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/physical_endpoints`. Coordinator and author of the reviewed README
and scope statement: `/root`. Review date: 27 November 2026,
America/Los_Angeles.
Issue 149, task `cliff40-15`, PR 166, original Wilson–Majorana route,
theta zero. Immutable scientific input:
`1f014a7797c1b7c8b9208652b4343c710bf8ae8f`.

**PASS: the reviewed statements preserve the original acceptance and
assign zero additional credit.** B08.3 retains its exact ledger status
`partial`; its complete acceptance remains unproved. The final
verification manifest is a required delivery artifact to be generated
and checked by `/root` after this frozen review. That later artifact is
not claimed to have been independently reviewed here.

This is a separately tasked internal AI scope audit, not external human
refereeing or formal verification. I did not author the reviewed
[README](../README.md) or
[acceptance statement](unchanged_acceptance.md). I authored the
mass-reflection calculation. This audit is therefore **not an independent
analytic review of my own symmetry result**. Its distinct analytic review
is [the coordinator's review](../endpoints/coordinator_analytic_review.md).
My separate analytic review of the longitudinal calculation is retained
under its own author and scope. The source-tail analytic review is
[the review by `/root/longitudinal_mass`](../weak_coupling/reviews/longitudinal_analytic_review.md),
which explicitly includes all three coordinator contributions.

## 1. Exact input and accounting

I independently recomputed the Git blob hash and byte length of all 66
files in the captured consistency mirror and matched every one to the
complete immutable input tree. There were zero mismatches. In particular:

| Input | Git blob |
|---|---|
| Canonical ledger | `4a0f975695c375749f5ec003b4810b16af37dee8` |
| Each of the two identical assessment files | `6129dd40cc2124f3e68b995aec6caff7312fae50` |
| Original Ward condition | `9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba` |

I read the canonical B08 acceptance, its B08.3 part, both conjunction
clauses, the whole-or-zero scoring rule, and the matching assessment
records. The map remains 1.3.0 with 75 original milestones and 81 atomic
gates. Native original and native four-corner totals remain 25 and 26.
The Wilson–Majorana total is exactly

\[
\frac{202}{5}+0=\frac{202}{5}=40.40<40.45.
\]

B08 has divisor five, and B08.3 has one credit unit. Its full weight is
therefore \(1/5\). Its `partial` status earns zero, as do additional
partial calculations, tests and review. If the complete unchanged atom
were subsequently proved and separately accepted, the arithmetic would
instead be

\[
\frac{202}{5}+\frac15=\frac{203}{5}=40.60.
\]

The target 40.45 does not justify splitting the atom or awarding part of
its weight. No such revision or award is proposed. I changed no ledger,
assessment, author proof or acceptance statement.

## 2. The original tuning choices remain available

The [original condition, section 2](../longitudinal/sources/original_condition.md)
uses the original bare-mass cap, original current determinant and original
physical readout:

\[
m_N\in[-1/2592,1/2592],\qquad
\delta_N(m_N)\ne0,\qquad
t_N=N/3,\qquad g_N^2=K_0/\log N,
\]
\[
N\,\mathfrak m_N(m_N)\longrightarrow0.
\]

The original regulator prescription has \(3\mid N\) and \(N\ge6\).
The reviewed packet adds no universal minimum cutoff such as 36 and
does not demand tuning at a cutoff outside the chosen construction's
required sequence. Its references to 36 concern a stated finite domain,
a finite fixture, or an integral that was not evaluated. One positive
\(K_0\) is fixed along the prescribed sequence; its value is not forced
to one and is not allowed to vary with the cutoff to evade that sequence.

Exact zeros are sufficient. Quantified residuals satisfying the displayed
scaled limit remain admissible. Both routes retain the nonzero original
determinant at the actual chosen masses. Uniqueness, a positive mass
derivative, positivity of the determinant throughout the whole cap,
opposite endpoint signs, the particular Gram estimates, and a physical
spectral gap are not made universal requirements. Fixed-period ordered
weak-coupling roots are correctly distinguished from the required running
sequence. Other complete existence arguments remain available.

The conditional clause for a prescribed physical output coupling also
matches B08.3: when the chosen construction fixes such an output, the
mass condition must hold at that same physical coupling. Choosing a
different bare curve does not discharge that conditional obligation.
The packet does not impose an output condition on every construction
or replace a prescribed output curve by the displayed bare sequence.
B08.4 compatibility and B08.5 source identification/locality remain
separate unchanged obligations; their full completion is not added to
the B08.3 atom.

## 3. The longitudinal upper bound is not a tuning theorem

The exact mass shift remains

\[
\mathfrak m-m=\frac{b_1\tau_2-b_2\tau_1}{\delta}.
\]

The new complete real Gram bound controls its numerator from above.
Positivity of that bound or of the earlier Wronskian does not establish
the required small ratio. The README labels the quantitative targets
in equations (23)–(24) of the longitudinal proof as **unproved sufficient
conditions**. The first is imposed throughout the cap for that particular
continuity argument; the second is imposed at its two endpoints.

If those hypotheses held, the arithmetic would give

\[
\delta\ge
\frac{c_1\partial_0^cc_1-c_2\partial_0^cc_2}{4}>0,
\qquad |\mathfrak m-m|\le\frac4{20736}=\frac1{5184},
\]
\[
\mathfrak m(1/2592)\ge\frac1{5184},\qquad
\mathfrak m(-1/2592)\le-\frac1{5184}.
\]

The packet does not assert the hypotheses or convert this implication
into an evaluated endpoint sign. The derivative estimate also does not
assert a positive physical mass slope. The exact longitudinal direction
\(B_0\mapsto B_0+\mu\chi\) retains the additive mass shift \(\mu\),
whereas adding a multiple of \(\partial_0^cT_0\) cancels from the mass
readout. The corrected README states that derivative explicitly.

## 4. Conditional source tails preserve their actual boundary

I read the complete new tail proof and its separately attributed analytic
review to check the claimed acceptance consequences. The probability
law used for these estimates is the positive law weighted by the norm
of the complete source polynomial and the original Wilson Boltzmann
factor. It is not identified with the original signed physical
normalization. Complete higher clover-current families retain their
actual degree; the fixed-degree asymptotic assertion is not stated
uniformly in growing current degree.

The conditional event concerns

\[
S_W(U)-\min_{V_e}S_W(U_{e\leftarrow V_e}),
\]

where only the one link is changed in the comparison and every original
link remains integrated in the law. The all-link estimate has the exact
factor \(4N^4\) and power \(N^{4-s/K_0}\), so fixed \(s>4K_0\) gives
the stated decay. It is not an estimate for absolute plaquette size.
The actual periodic field with \(6\mid N\) in section 6 has all these
conditional excesses zero while

\[
S_W=2N^4,\qquad
F_{01}=-\frac{i\sqrt3}{2}\sigma_3,\qquad
\|I-\operatorname{Ad}U_{01}\|=\sqrt3.
\]

Its probability is not calculated. Thus this witness limits the proposed
inference from small conditional excesses; it is not a theorem denying
physical concentration or tuned masses. The positive-mass Pfaffian
comparison is correctly restricted to \(m>0\). The negative-endpoint
inverse estimate is conditional on an admissible background and does
not remove the rough-field integral or assert a physical mass gap.

No source-weighted dominance of that admissible set, required comparison
with the signed normalization, or longitudinal physical Ward ratio is
supplied. Their absence blocks this proposed use of the tail estimates;
they are not new universal requirements for unrelated complete tuning
arguments. Combining these tails with an unquantified Gram upper bound
does not establish the missing mass construction.

## 5. Symmetry, counts and provenance

The README accurately confines the mass-reflection result to its
\(-8-m\) Wilson branch, its staggered current, and its stated spin
boundary behavior. It infers no original-cap endpoint sign from it and
no current-quotient parity from the nonzero odd partition coefficient.
As disclosed above, analytic independence for this result comes from
the coordinator's separate review, not from this audit by its author.

I checked the three primary certificates and their declared group lists:

\[
8+8+7=23.
\]

Their counts match the README. Replays, source pins, individual monomials
inside a group, snapshots and this scope audit add no primary scientific
groups. The proof-checker-review bindings match the frozen records.
The source-tail review explicitly checks the coordinator's norm-valued
extension, exact quadratic minimum estimate and all-link union. Its
independent replay matches the eight-group certificate byte for byte.

The coordinator's consistency record reports successful milestone and
coordination validators and all 18 coordination tests. I read that
record and independently checked the 66 input file bindings; I did not
rerun those three consistency commands during this scope audit. Those
tests certify consistency, not a physical integral or an analytic
large-cutoff estimate. The full physical integral at 36 remains
unevaluated, and no scientific credit is inferred from the finite
fixtures at that period.

The initially ambiguous ledger status, mixing direction and residual
determinant wording were corrected by the coordinator before this
snapshot. The linked source-tail review now exists at the README's exact
path. No unresolved scientific scope or count/provenance issue remains
in the frozen README or acceptance statement. The final manifest remains
the explicitly recorded delivery dependency to be checked by `/root`.
The adjacent snapshot binds this review, the reviewed files, unchanged
input bookkeeping and observed verification records without a hash cycle.
