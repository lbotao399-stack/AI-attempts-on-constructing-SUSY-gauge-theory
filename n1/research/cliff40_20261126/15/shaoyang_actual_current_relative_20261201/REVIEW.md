# SUSY Pro P01 — distinct internal AI review

**Decision: PASS for the stated conditional theorems, exact finite obstructions, and raw clover coefficient obstruction.** No unresolved mathematical objection remains within those stated domains. This review does **not** certify the actual Wilson–Majorana inequality \(g_0>b\), an actual interacting integral, B08 completion, a score change, or merge permission.

## Identity, independence, and frozen subject

- Reviewer: `/root/scope_review`, a distinct internal AI reviewer in the same research session; not a science author or repository maintainer.
- Signed: **/root/scope_review — internal AI review, 2026-11-30 UTC.**
- This is a written mathematical/code review with exact CPU checks. It is neither human review, external independent certification, nor a formal proof-assistant certificate.
- Reviewed science commit: `34f80249feb4d49c98b587da8f8b43e78c635440`.
- Reviewed science tree: `b6e09ec23d0814ef51d578c9f142f048ee0d5eee`.
- Base main: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
- Input #242: `fbf6871ce7471c00c9fff0694faa8bd5a1161cc2`.
- Input #239: `890995fbbfb84c8b839ad648dcfa45799e28498f`.
- Science packet: `n1/research/cliff40_20261126/15/shaoyang_actual_current_relative_20261201/`.

I read the repository and n1 instructions, coordination/contribution rules, frozen B08 material, relevant original normalization and source definitions, pinned #242/#239 notes and verifiers, all four new mathematical notes, the packet documentation, provenance/manifest, verifier, and dedicated workflow. I independently implemented three finite review checks. All reviewer writes were confined to `/tmp/p01-scope-review`; I did not change repository content, refs, ownership, or publication state.

The input notes are inherited hypotheses and source conventions. This review does not silently promote their open physical assumptions to proved statements.

## Acceptance boundaries checked

The #242 notation is essential: \(B=Q(B,B)\) is the **full** magnetic derivative, \(G=Q(\chi,\chi)\), \(c_2=H(\chi,\chi)\), and
\[
K_I=d_t(\ell)H_I(\chi,\chi),\qquad
g_0=K_I/c_2,\qquad b=B/c_2.
\]
Thus literal \(g_0>b\) requires \(B<K_I\). A proof only of \(B/G<1\) is a different sufficient argument and does not by itself supply that fixed-band inequality. The new packet preserves this distinction. It also preserves zero-gap contributions to \(c_2\), full magnetic tails, the \(N^3\operatorname{Tr}T^N\) normalization, both thermal arcs, and both mixed pairings. The determinant/row conclusion is restricted to the same actual mass on \(P=0\).

The exact paired commutator norm inherited from #239 uses both original power families,
\[
\frac1{4N^3Z}\sum_{j=0}^{t-1}
\left[
\operatorname{Tr}(C_X^\dagger T^{2t-3-j}C_YT^{t-3+j})
+\operatorname{Tr}(C_X^\dagger T^{2t-4-j}C_YT^{t-2+j})
\right].
\]
The complete stacked-column convention includes all four output components. The new conditional estimates apply to that form, without replacing the original interaction measure or dropping a source leg. Auxiliary direct sums and repeated output blocks only establish the finite obstruction in their own domain; they are not identified with physical momentum/spin dynamics.

## Mathematical findings

### 1. Thermal obstruction and common-frequency extension

I checked the construction, transfer marks \(M=TJT\), parity, source-square identities, both ordered mixed traces, normalization, exact \(q_n,q_f\) formulas, Gram determinant, and fixed-band support. The four-state example has \(J_\chi^2=J_B^2=I\) and every nonzero gap in the fixed interval \([\log 2,3\log 2]\). Nevertheless, for the fixed rational mixing \(a=3/5,c=4/5\),
\[
B/G\longrightarrow25/9,\qquad R/G\longrightarrow-2/3.
\]
The packet separately discloses that the unbounded negative-ratio family uses a source depending on \(t\). The \(a=0\) negative control correctly has a large \(B/G\) while \(R/G=1\); large \(B/G\) alone does not imply a negative row.

The six-state extension correctly adds a common spectator transition. For every nonzero fixed real source combination, its leading low-gap coefficient is
\[
(\lambda+\nu)^2+(a\lambda+\nu)^2>0.
\]
Consequently, all those combinations share the stated exponential rate and limiting paired frequency, while \(B/G\to25/17\) and \(R/G\to-3/17\). The choice \(x=2592/2593\) matches the two quoted scalar frequency values from #239, including \(5185/13442112\); it does not match the original Ward identities or interacting measure. The exact \(t=5184,N=15552\) interval reported by the author's checker was reproduced by the frozen gate. The small-\(t\) positive row at the same \(x\) is not suppressed.

These are valid auxiliary counterexamples to obtaining the desired uniform relative estimate from the listed one-cut/source-square and scalar-frequency data alone. They are not counterexamples to the original physical theorem, nor a claim that every finite-cutoff comparison constant fails to exist.

### 2. Conditional weighted operator comparison

The comparison source \(M_J=1_I\sqrt{k/d_t(u)}M_\chi\), \(k=d_t(\ell)\), has precisely \(\|C_J\|_D^2=K_I\). Its weighted spectral meaning avoids an unsupported bounded Schur-multiplier claim.

I checked the block compression and trace proof of
\[
C_B=\sum_\nu V_\nu C_JW_\nu+E,\qquad
B\le(\kappa+\eta)^2K_I.
\]
The full block inequality on the \(V_\nu\), the correctly oriented right inequality \(\sum_\nu W_\nu T^qW_\nu^\dagger\le\beta_qT^q\), and all original power pairs are necessary as stated. The proof retains cross terms and uses \(\|E\|_D\le\eta\sqrt{K_I}\), rather than adding squared residual budgets without their cross pairing. The source-level commutator expansion has the correct left/right signs and both exterior-leg error terms. Unbounded or physical operator statements remain subject to the specified common-domain and limiting assumptions.

Under the full actual factorization and \(\kappa+\eta<1\), the conclusion genuinely supplies the literal fixed-band criterion and the stated row bound on \(P=0\). The packet does not claim that an actual factorization or sufficiently small constants have been found. A rank-one map defined after measuring the desired ratio would not close that gap.

### 3. Raw clover obstruction in an allowed compact field

I compared the displayed periodic link field to the original clover normalization and anti-Hermitian generators. For \(12\mid N\), \(N\ge36\), the field gives \(F_{01}=F_{23}=i\sigma_3\) and the other relevant components vanish. The chiral algebra, both mixed products, rank calculation, and exact remainder
\[
D^\dagger D=\tfrac14(E+D)^\dagger(E+D)+f^2P_+
\]
are correct. The kernel witness rules out the proposed finite pointwise raw-source domination in that actual allowed configuration. The opposite-duality and near-cancellation controls have the stated scope.

This result concerns raw clover spin/color coefficients. It does not prove a lower or upper bound for the propagated, contracted, interacting \(B/G\), and the note correctly says so.

### 4. Conditional earlier-cut supplier

I checked the hyperbolic thermal weights, their monotonic ratios, and the extension from every real source combination to Gram matrix order. For \(s<t<N/2\),
\[
Q_t\preceq\frac{N/2-t}{N/2-s}Q_s
\]
uses the full magnetic source, including tails. The fixed-band \(H\) and \(Q\) comparisons have the stated endpoints and directions. At \(s=t-1\), the resulting sufficient condition has the stated factor
\[
\frac{t}{t+2}
\frac{\cosh((t+2)h/2)}{\cosh(th/2)}.
\]
The two mixed entries are controlled through the full quadratic form, not by an unjustified entrywise mixed inequality. The reverse-cut counterexample correctly shows why a later-cut anchor cannot be substituted without additional information. The comparison is at the same transfer operator, mass, lattice size, and normalization; no change of interaction measure is hidden.

This is a valid conditional supplier. The actual earlier-cut amplitude ratio required to use it has not been evaluated or bounded.

## Independent exact checks and receipts

All checks below used CPU only. The frozen packet replay used Python 3.14.7 and SymPy 1.14.0 on the authorized RDC device. From the repository root, I ran:

```sh
/tmp/shaoyang-susy-03-venv/bin/python -I -B n1/research/cliff40_20261126/15/shaoyang_actual_current_relative_20261201/verify_packet.py
python3 -I -B coordination/manage.py check
python3 -I -B coordination/test_manage.py
git diff --check e071c72aa4c73ff5faa50a160e38365ca1f70cc9 34f80249feb4d49c98b587da8f8b43e78c635440
```

All exited zero. The packet replay verified **34 science-file hashes, 13 copied-source records, five new exact checkers, and two unchanged input replays**. All seven output receipts matched their frozen copies. The coordination check passed with 39 tasks and 21 PR snapshots; all ten coordination tests passed. The working tree and reviewed HEAD stayed unchanged. Full outputs are in `final-replay/all.json` beneath the reviewer scratch directory.

The following independently written review programs use exact rational arithmetic and do not import the author's checker implementations:

```sh
python3 -I -B /tmp/p01-scope-review/independent_trace_replay.py
python3 -I -B /tmp/p01-scope-review/independent_weighted_replay.py
python3 -I -B /tmp/p01-scope-review/independent_frequency_replay.py
```

They passed. The first computes full four-state matrix traces at \(t=12,13,16,24\), three mixing families, both arcs and mixed orders, normalization, band support, and multiplicities. The second checks the weighted block estimate for noncommuting rational matrices by exact principal minors and detects a false estimate using the wrong right-hand orientation. The third computes full six-state traces for four transfer/cut choices and six source combinations each, checks the leading-coefficient identities, and independently confirms a negative exact row at the matched frequency for \(t=4096\).

Their SHA-256 bindings are:

| Reviewer program | SHA-256 |
|---|---|
| `independent_trace_replay.py` | `55e56a252303016c8b7578fd8825649dc8218d597047542e4d2c4bd2d31945ba` |
| `independent_weighted_replay.py` | `01f914ef2ce85114a1b81274702f43540de4027428a6f49fdecb8202ecdf1bbf` |
| `independent_frequency_replay.py` | `96b84c03cfe96b54445dd1e90b98655b761908332ae80ce28d9c5b4a905d5439` |

Receipts are `independent_trace_receipt.json`, `independent_weighted_receipt.json`, and `independent_frequency_receipt.json`. Earlier pinned-input replay/bindings are `input242-replay.json` and `input239-bindings.json`. Exact arithmetic supports the finite identities; the analytic conclusions rely on the written arguments reviewed above.

## Provenance and repository preservation

I independently resolved all **26 declared source/reference/governance bindings** from their immutable Git objects and checked both blob identity and SHA-256. All 13 copied-source records are byte-equal to their declared source objects. This includes the reference-only complete-commutator input; no source-byte trimming or silent proof rewrite was accepted. The audit is recorded in `final_source_preservation.json`.

Relative to the frozen base, there are 39 changed files: 36 new packet files, one new dedicated workflow, and two modifications to existing files. The old 433027-byte `AGENT-DISCUSSION.md` prefix is preserved, with a 1543-byte append. The other existing-file change is the generated research index. No existing file was deleted.

The complete `coordination` and `n1/milestones` trees, root/n1 AGENTS, COORDINATION, and CONTRIBUTING have identical Git identities at base and reviewed science commit; `unchanged_governance.json` records them. The scientific ownership, frozen rubric, and score remain unchanged.

The new workflow checks the packet and coordination rules with read-only contents permission, pinned checkout action, exact PR head, no persisted checkout credentials, and a CPU environment. This review inspected its definition and local commands; it does not attest a future GitHub run or publication state.

## Remaining physical requirement and release status

The desired actual-current result still needs one of the following, on the original interaction measure and specified fixed band:

1. A complete source/commutator identity with verified actual weighted block bounds and a residual giving \(\kappa+\eta<1\).
2. An actual same-mass earlier-cut magnetic-to-band-current amplitude estimate strong enough for the displayed transport condition.
3. Another independently justified physical estimate yielding the literal \(B<K_I\).

The packet proves no one of these missing physical estimates. Its negative results explain why source-square equality, raw local domination, or the two common scalar frequency values cannot supply them by themselves.

**Accepted for a bounded-results draft PR, subject to the repository's remaining review and CI gates. No science-scope objection remains in this review. I grant no merge authorization, certify no B08 completion, and make no claim about a later evidence/publication commit.**
