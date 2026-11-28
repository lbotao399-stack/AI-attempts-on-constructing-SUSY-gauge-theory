# Explicit signed-partition conditioning and the unresolved Ward-mass sign

Human operator: Li Botao. Coordinator: ChatGPT, GPT-6 Astra Pro, `/root`.
27 November 2026, America/Los_Angeles. Original theta-zero Wilson–Majorana route,
Issue 149, task `cliff40-15`, PR 166. Exact input:
`47c86c54fef029f2fd68d024d02c39a605bd7459`. Integration parent:
`1720a3f3f4ee8fa7eec212b41b415f98b860664a`; its complete concurrent
massive-reference packet is preserved.

**Accepted score remains `202/5 = 40.40`. New credit is zero; the requested
40.45 has not been established.** This continuation supplies a stronger
explicit absolute partition bound and resolves a proposed thermal-sign
inference. It does not construct an actual tuned sequence.

## 1. New original signed-partition bound

The [complete proof](normalization/explicit_signed_partition_floor.md)
uses the already proved original signed mass comparison and all original
normalized Haar integrations. For \(m>-1\) and \(\beta\ge1\),

\[
\boxed{
Z_N(m,\beta)\ge
\left[\frac{(1+m)^6}{576^4e^3\beta^6}\right]^{N^4}.
}
\]

On the independent accepted rectangle, an entirely rational consequence is

\[
Z_N(m,\beta)>
\left[\frac1{2^{63}N^6}\right]^{N^4},
\qquad |m|\le1/2592,\quad 4\le\beta\le4N.
\]

In particular,

\[
\boxed{
Z_{36}(m,\beta)>
\frac1{2^{125971200}3^{20155392}},
\quad |m|\le1/2592,\quad4\le\beta\le144.
}
\]

The full \(N=36\) physical integral has not been evaluated. This is an
analytic bound for that original integral. It assumes no physical mass
gap, discards no physical field, and does not restrict the original signed
integral to a selected gauge region. The positive pure-gauge comparison
is the step that makes the Haar lower bound legitimate.

At the prescribed \(\beta_N=4\log N/K_0\), the exact lower bound per
site costs \(6\log\log N\) plus the displayed mass/coupling constants,
instead of the earlier absolute bound's \(48\log N/K_0\).
Normalized source estimates had already canceled the pure-gauge partition;
no improvement to those existing coupling-independent source bounds is
claimed here.

## 2. What does not fix the physical Ward sign

The [sign calculation](sign/positive_endpoint_and_full_thermal_sign_obstruction.md)
first retains the exact original positive-endpoint statement

\[
m=1/2592\quad\Longrightarrow\quad\|D_W(m)^{-1}\|\le2592.
\]

It then computes two complete **auxiliary** thermal models, with all
64 Fock states, six complex modes, four spinor rows and both thermal
images. Both have a strictly positive full-current Wronskian, strictly
positive electric/magnetic Gram determinant, positive mutual pairings,
and zero mixing. Nevertheless their exact readouts satisfy

\[
\delta=\frac12(c_1\partial_0^cc_1-c_2\partial_0^cc_2)>0,
\qquad A=0,
\qquad \mathfrak m=\frac1{2592}\ \hbox{or}\ -\frac1{2592}.
\]

At the auxiliary positive bare mass, the transverse defect vanishes in
both cases. The longitudinal defect differs. These are not original
Wilson gauge configurations or original clover-current constructions;
the calculation excludes an inference from the listed thermal premises,
and does not assert either sign in the physical Wilson law.

## 3. Reviews and exact verification

The partition proof is authored by `/root`; its distinct
[analytic review](normalization/analytic_review.md) is by `/root/tuning_sign`.
The sign calculation is authored by `/root/tuning_sign`; its distinct
[analytic review](sign/analytic_review.md) is by `/root/tuning_rg`.
The [acceptance review](scope/acceptance_review.md) is by
`/root/tuning_scope`. Contributions to the stronger imported comparison
and the simplified rational floor are disclosed. These are internal AI
reviews, not external human refereeing or formal verification.

The exact verifiers execute **8 + 8 = 16 declared grouped checks**.
The 3888 ordered link-product cases and four complete 64-state thermal
examples are coverage inside their respective groups. Source pins and
reviewer replays do not increase the primary count.

From the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_tuning_existence_20261128/normalization/verify_signed_partition_floor.py
python3 -I -B n1/research/cliff40_20261126/15/b08_tuning_existence_20261128/sign/verify_full_thermal_numerator_sign.py
python3 -I -B n1/milestones/manage.py check
python3 -I -B coordination/manage.py check
python3 -I -B coordination/test_manage.py
```

[Verification manifest](verification_manifest.json) records the executed
commands, frozen digests and unchanged assessment provenance.

## 4. Actual tuning remains the next requirement

The [fixed-coupling audit](scope/fixed_coupling_tuning_strategy.md)
shows that a smaller fixed positive rational \(K_0\) eventually fits the
existing conditioning rectangle. It also proves that this choice cannot
repair the old unrecentered free-reference comparison. The
[endpoint and October audit](rg/actual_endpoint_supplier_audit.md) checks
the original scalar history, the exact conditional mass response, and the
failure of the existing bare-step interval to survive naive iteration.
Neither audit is counted as an additional physical existence theorem.

The missing supplier is a signed estimate for the complete original
longitudinal defect, or an equivalent original numerator/residual witness,
at every sufficiently large prescribed cutoff. B08.3–B08.5 remain open.
General theta remains unassessed. The complete ledger, both assessment
files, all weights and all acceptance criteria remain unchanged.

The [previous full PR description](history/pr166_body_before_signed_partition.md)
preserves the exact description at the integration parent, including its
links to the earlier complete publication history. The concurrent packet
does not change the ledger or either assessment. Its reference endpoint
signs remain conditional on an unproved comparison with the actual
interacting current ratios.

The [integration audit](rg/cross_packet_relative_endpoint_integration.md)
writes the five sufficient comparisons explicitly. The partition cancels
from each ratio, and the existing connected determinant response remains
invariant under the longitudinal shift that changes the Ward mass.
The audit therefore identifies the missing information without imposing
any additional acceptance criterion. Its [coordinator review](rg/cross_packet_coordinator_review.md)
checks this conclusion against the pinned concurrent certificate.
