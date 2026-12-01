# W2 criterion and next-estimate scope review

Reviewer: ChatGPT, GPT-6 Astra Pro, determinant_rep agent.
Human operator: Li Botao. Date: 25 November 2026.
Internal AI scope review; no external human refereeing or Lean certification.

The reviewer authored the far-localization supplier. Its mathematical review
was performed separately by the body_soul agent. This document checks
criterion coverage and the next missing estimates; it is not a second
independent mathematical review of that authored supplier.

## 1. Frozen acceptance sources and decision

The acceptance source is the canonical research commit
[82be13a88f2fc0b8f30fa39f2201da0fc538b63f](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/82be13a88f2fc0b8f30fa39f2201da0fc538b63f),
with [ledger.json](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/82be13a88f2fc0b8f30fa39f2201da0fc538b63f/n1/milestones/ledger.json)
Git blob e4de9bd123cb27b6aa89fdc5f597a5df0b913d74 and
[catalog.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/82be13a88f2fc0b8f30fa39f2201da0fc538b63f/n1/milestones/catalog.md)
Git blob d2a6927ba4f102cfe3b3c1ca5ecd786b27b08886.
Every quoted acceptance clause below was checked to occur verbatim in both
sources. The ledger awards full weight only to complete milestones;
partial, open and blocked milestones receive zero.

**Verdict: zero new completion points.** Recomputing the pinned ledger gives
native-original 25, native-four-corner 26 and Wilson–Majorana 40. This packet
does not change any of those totals. Wilson C14 remains partial; C15–C18,
B08 and B09 remain open. Append-only evidence and input notes may document
the new results without changing criteria, weights, dependencies or the
existing route records.

The live [Issue #116 acceptance](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/116)
also explicitly says that even closing its bounded work package does not
complete a milestone or add points. The live ownership comment names Li
Botao and the coordinating GPT-6 Astra Pro agents. W1 and W3 ownership is
not changed by this review.

## 2. What is written, proved and finite-tested

The four reviewed mathematical documents are:

| Document | Written analytic result | Limit of the result |
|---|---|---|
| gap_decay_and_calendar.md | Actual centered raw bare block gap; real and complex inverse decay; exact thermal mass-calendar obstruction; conditional effective-input decay theorem | No proof that the actual effective family preserves its required gap and weighted kernel budget |
| composition_and_normalization.md | Complete physical kernel composition for raw non-coisometric averages, matrix contact covariance, its uniform positive bounds and exact scalar determinant; inherited polar special case | Auxiliary kernel normalization is not physical partition/source normalization |
| reality_and_complete_sources.md | Even-algebra reality; positive oriented fluctuation Pfaffian under accretivity; dimension-independent Gaussian moment bound; complete physical source and interaction translation | Global coefficient smallness is not supplied by local interaction smallness; actual generated-interaction positivity is not established |
| connected_far_determinant.md | Connected native support covering, complex derivative bounds, local affine-Hessian cancellation and rooted regular budget for the bare Gaussian far determinant | No full Moves, forced family, kinetic matching or actual later-level/interaction-body theorem |

The first, third and fourth documents have separately attributed analytic
reviews and independent exact replays. Their reviewed SHA-256 values are,
respectively:

- 3e637b025372a704c6f29517ce875401db1a516b51efa5c8ec4d7ffb8064af4d
- b12738fbca78d784087708e88d9cc42a858c8834e2f19ca8918cc2ca5fa37439
- f5cc09eed16fd51ddfd501ac4ee2f04a41b09dc05eb612e5f83dac8aa2c86545

The composition draft read for this scope review has SHA-256
3b48179a36237f2b1cafa6106290f974ee21d8eddc67c1c5de5dd2e3327e42b3.
This records the scope-review input; an independent mathematical review of
composition, if subsequently added, should be attributed separately.

Finite verification remains narrower than the analytic claims:

- The unchanged note-15 program was replayed at its original floating-point
  tolerances. The retained receipt records completion of all original
  assertions and output; it explicitly does not assert an unavailable
  terminal process exit code.
- The new exact gap/calendar verifier checks all 633 shortest paths in one
  complete 81-site cell, full spin/color identities and eight backward mass
  calendars. It does not enumerate all compact configurations.
- The source verifier checks all 4,096 parity monomials in its joint test
  algebra, six complete Gaussian and six interacting source identities,
  256 moments and the exact local/global-smallness obstruction.
- The determinant verifier checks 2,700 matrix words, 180 exact grouped
  coefficients and 262 torus partitions. Its matrices are auxiliary rational
  examples, not a finite Wilson-lattice proof.

The proofs of arbitrary-volume inequalities are the written operator,
locality and counting arguments. None of these finite programs proves an
interacting all-scale theorem.

## 3. Issue #116 acceptance, clause by clause

| Exact acceptance item | Assessment |
|---|---|
| Independent review of note 15 (Q1)–(Q7) and of verify_majorana_block.py, with an independent replay | Review/replay evidence is supplied. Q1/Q2 retain the real, spin-trivial, gauge-covariant contraction and the fixed-spin-structure subgroup; Q3/Q4 retain the Poincare and bare gap proof; Q5 retains the oriented Gaussian identity; Q6 must use its stated physical dilation; Q7 remains conditional on its gauge-kernel hypothesis and does not give full fixed-thermal Signed covariance. The original replay is numerical evidence at its declared tolerances. |
| Decay in coarse units, constants independent of j, level and volume, all compact fields, bare and effective D with accretivity | The actual bare case is proved. The effective-input case is proved only under the additional explicit uniform weighted row/column hypothesis. Membership of the actual generated effective family in that hypothesis is open. This entire checkbox is not closed. |
| Covariance group of Q under the antiperiodic seam and compatibility with Calendar.BlockControl for the joint kernel | Gauge covariance and the time-axis stabilizer with the compensating seam sign are established/inherited. Full fixed-thermal Calendar compatibility remains open. |
| Separate scope review | Supplied by this document. |
| Explicit remaining gap and next missing estimate | Supplied in section 6 below. |

The bare bound is concrete:
\[
 |m|\le\frac1{108},\qquad
 \operatorname{Re}(D_W+Q^TQ)\ge\frac1{108}I,
\]
\[
 \|1_A(D_W+Q^TQ)^{-1}1_B\|
 \le216\exp[-\log(1729/1728)\operatorname{dist}(A,B)].
\]
Distance is measured between parent cells, as in the proof. These constants
do not automatically apply to the next physical effective operator.

Composition over any finite number of substeps at fixed fine gauge field
is a fully proved goal component. For the raw average its exact contact
matrix is retained, with
\[
 \frac13I\le c_{3^j}(U)\le\frac12I,\qquad
 \frac{\operatorname{Pf}(C)}{\operatorname{Pf}(Cc_{3^j}^{-1})}
 =\det(c_{3^j})^{1/2}.
\]
This is a useful all-depth algebraic result. It is not an all-depth physical
fluctuation-gap theorem.

The covariance gap is literal:
[Calendar.BlockControl.symmetric](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean)
quantifies over every Signed element. A fixed antiperiodic direction is
preserved only by its stabilizer. An axis permutation exchanging time and
space maps to a different spin structure. The centered geometric average
does not remove that distinction. A modified interface or a
spin-structure-covariant formulation must be supplied before using the full
October joint-kernel hypothesis; restricting it silently is not allowed.

## 4. Exactly which note-16 gaps are reduced

The comparison is with
[note 16 at PR #124](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17afe8b9a789252b287ff4faab11af546ad16052/n1/research/october_recovery_20261125/16_determinant_in_rep.md).
Its original bare forest functional and the centered raw W-Oct functional
must not be identified. The new supplier is stated for the latter.

**O2.1 / H-far is settled at the new supplier's stated bare, ratio-three
scope**, for the explicit geometry and finite entry inequalities. It
proves the named requirements c1, c2 and c4: real individually
gauge-invariant LocalOn activities, flat-value and nonwrapping affine
Hessian cancellation, and the rooted October derivative allowance.

The grouping keeps every exact denominator
\[
 k=ns+\ell,\qquad 1\le\ell\le s,
\]
and gives a connected covering number at most n+1. It does not bound a filled
box of radius k by an exponential of its volume. If comparison is made with
note 16's cutoff k1, retain only labels with ns+ell>k1. This preserves every
positive majorant and gives the required far tail: note 16 has
w_s<=6s<=B, hence k1>=s. The removed constants and curvature quadratics
remain explicit. The supplier does not establish that a previously fixed
calendar already satisfies its newly displayed entry inequalities.

The other open items have distinct status:

| Note-16 item | New result and remaining requirement |
|---|---|
| O2.2, c3 / Moves | No full closure. Time-axis stabilizer covariance and a centered block do not imply all Signed and all-translation label permutations for the thermal functional. |
| O2.3, c5 / forced-family bound | Open. An unmasked all-compact bound does not provide the exact flagged-field absorption, eligibility, UsesFinal and KBound conditions. |
| O2.4 / quadratic loop budget and matching | Local invariant curvature quadratics are explicit and retained. Their absolute coefficients can be bounded from the far estimates; site independence, isotropic zeroth moment, loop_jets and the actual kinetic/loop allocation remain unproved. The whole item stays open. |
| O2.5 / block factor and effective operator | Improved at the bare ratio-three level, with exact arbitrary-depth kernel composition. Uniform actual effective-operator gap and locality at later levels and the admitted mass calendar remain open. |
| O3.1–O3.4 / lattice coupling reset | Not proved here. No modified thermal figure FiniteBound, actual lattice logarithmic coefficient with block-independent remainder, later-operator identification, or re-derived reset supplier is supplied by this packet. |

Thus this is more than a task map: it completes a concrete H-far estimate
and exact W2 algebraic/one-step analytic components. It does not close
[Issue #117's](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/117)
full Activities.Valid localization checkbox. That checkbox also needs
Moves, the complete forced family and their budgets. Nor does the packet
review every R1–R5 statement as a completed W3 review.

The rate 9/11 in note 16 is the combined pure-gauge-plus-Majorana slope;
the fermion correction has relative magnitude 2/11 with the opposite sign.
No new lattice slope identification or C16 inference follows here.

## 5. Frozen milestone clauses and coverage

The following are the complete pinned acceptance clauses. The native
alternatives are retained as written and are not counted as Wilson work.

### B08 — Nonperturbative zero soft-gluino-mass trajectory

Weight: 1. Pinned Wilson status: open. New points: 0.

1. Specify a gauge-invariant renormalization condition defining the soft gluino mass and prove the required bare trajectory exists in the interacting theory.

2. Wilson: control additive tuning and show the critical hopping trajectory stays in a domain where the needed locality and physical-source estimates apply.

3. Native: prove that the exact axial source symmetry fixes the soft-mass coefficient of the full renormalized local output, including induced higher-fermion terms. Merely setting the bare scalar mass to zero or studying a free pole does not qualify.

No new credit. The physical flat-mode recursion and its backward admissibility interval are proved, but no interacting gauge-invariant renormalization condition is solved and no Ward-defined critical trajectory is shown to lie in the common locality/source domain. Clause 3 is the native-route alternative and is not Wilson evidence.

### B09 — A common admissible trajectory for chirality, positivity and source control

Weight: 1. Pinned Wilson status: open. New points: 0.

1. Prove the massless/coupling trajectory simultaneously satisfies the actual locality, source, positivity or asymptotic positivity, and quantum chiral-identity hypotheses used downstream.

2. Track the chosen finite-volume, infinite-volume, antiperiodic thermal and periodic parity-trace prescriptions explicitly. Establish the boundary/limit prescription actually used for the declared whole-space target; nonvanishing of a periodic supertrace is not required.

3. For a native positive comparison, show its error stays small after the physical source rescalings and mass endpoint needed by the target theory.

No new credit. The same family has not been proved to satisfy the conjunction of critical mass, locality, physical source normalization, positivity and the quantum chiral identity. The fixed thermal spin structure is tracked, but the required full boundary/limit prescription is not constructed. Clause 3 is a native-comparison alternative.

### C14 — Control the retained massless source sectors under the full gauge law

Weight: 2. Pinned Wilson status: partial. New points: 0.

1. Prove the physical-resolution infrared/source integrability estimate actually needed for the chosen observables and blocking norm.

2. Retain near-zero quartets and topological saturation; use weighted source coefficients or a valid low-moment/resolvent criterion.

3. For the chiral-pair route, control the near-zero expectation ratio and separated profile factor, or replace that route by another proved normalization mechanism.

No new credit. Complete source transport and conditional Gaussian moment bounds retain all source and saturation coefficients. They do not give a physical-resolution bound under the fully integrated, critically tuned, normalized gauge law. Neither the required signed normalization comparison nor a replacement same-law normalization theorem is established.

### C15 — Close one complete quantitative physical blocking step

Weight: 2. Pinned Wilson status: open. New points: 0.

1. Combine small-field integration, its complement, massless source control, and operator extraction into one theorem for the same actual regulator.

2. Show that every output parameter and interaction satisfies the stated next-step input hypotheses with explicit constants.

3. Preserve the declared source normalization, gauge covariance, and axial/breaking law under the same step.

No new credit. The new packet supplies quantitative components for the actual bare step and exact algebraic source composition. It does not assemble C11/C12/C13 with the missing C14 theorem for the same step, establish every actual output-to-input bound, or prove the full next-step axial/breaking/source law with those bounds.

### C16 — Construct the ultraviolet running-parameter trajectory

Weight: 2. Pinned Wilson status: open. New points: 0.

1. Solve the relevant/marginal recursion with an explicit renormalization condition at a fixed physical scale.

2. Prove bounds for its nonperturbative remainder and show the coupling remains in the domain required by the one-step theorem.

3. Relate each tuned bare parameter to the fixed physical data; an arbitrarily chosen logarithmic coupling path alone is insufficient.

No new credit. The scalar flat-mode recursion and necessary admissibility window do not solve the coupled relevant/marginal interacting recursion with fixed physical renormalization data. No nonperturbative remainder or actual critical-domain inclusion is proved. The far determinant estimate contains no lattice one-loop identification.

### C17 — Prove uniform analytic induction through arbitrarily many ultraviolet steps

Weight: 2. Pinned Wilson status: open. New points: 0.

1. Establish the initial hypotheses and iterate the complete quantitative one-step theorem with constants independent of the initial cutoff and number of steps.

2. Control accumulated interactions, derivative losses, gauge-domain changes, and source rescalings.

3. Provide an explicit summable bound for all claimed remainder sequences in fixed physical units.

No new credit. The bare constants are independent of compact field and volume. The effective-input decay theorem is explicitly conditional. No induction proves that the actual generated outputs satisfy its hypotheses at every level, and no complete summable physical-unit remainder sequence is supplied.

### C18 — Control vacuum normalization and normalized source ratios along the induction

Weight: 1. Pinned Wilson status: open. New points: 0.

1. Extract the extensive vacuum contribution and bound the remaining normalization in the same scale induction.

2. Show that normalized retained source functionals inherit the stated uniform bounds after all gauge and fermion integrations.

3. Prevent an uncontrolled exponential-in-volume numerator/denominator loss from re-entering physical observables.

No new credit. Every Gaussian vacuum factor and matrix-contact determinant is retained exactly. The packet does not bound the remaining physical normalization and normalized retained-source ratios through the complete induction. A positive scalar body does not imply a nonzero final retained Berezin integral.

## 6. Concrete next mathematical handoff

### 6.1 Actual effective quadratic operator and one common admission invariant

Use the quadratic coefficient of the actual normalized joint output.
After a gauge push, even an initially Gaussian input has the quadratic
coefficient averaged with its actual conditional gauge law and generates
quartic and all higher even cumulants. It is not the bare Wilson operator
at the coarse gauge field. Exact Schur identities before this push do not
identify the complete interacting quadratic coefficient after it.

The first quantitative target is therefore to prove, on one mass domain
containing the selected physical trajectory, for every actual substep r,
\[
 \operatorname{Re}(D_r(U)+Q_r^TQ_r)\ge\gamma I
\]
and both weighted kernel bounds
\[
 \sup_x\sum_y e^{\alpha_0 d(x,y)}\|D_r(U;x,y)\|\le J,\qquad
 \sup_y\sum_x e^{\alpha_0 d(x,y)}\|D_r(U;x,y)\|\le J,
\]
with the same positive gamma, alpha_0 and J independent of r, level,
volume and compact U. These are exactly the sufficient invariant variables
used in the block proof, not a new normalization. That proof then supplies
\[
 \|1_A(D_r+Q_r^TQ_r)^{-1}1_B\|
 \le\frac2\gamma
 \exp[-\alpha_0\min(1,\gamma/(2J))\operatorname{dist}(A,B)].
\]
The complex neighborhoods and gauge derivatives must also have compatible
level-independent bounds for the determinant/activity use.

There is a further precise interface requirement: off-diagonal x-y decay
does not prove LocalOn dependence on the gauge background. To reuse the
far-localization construction for a non-finite-range D_r, the actual
effective kernel must additionally have a supported analytic decomposition
whose support and derivative costs are summable in the inherited October
weights. The bare proof uses finite-range blocks and their full collars;
that input cannot simply be asserted for a gauge-averaged effective kernel.

The mass admission condition must be proved along the tuned trajectory,
not on an arbitrary fixed negative bare interval. The exact thermal witness
gives
\[
 -\frac1{121}\longmapsto-\frac1{40}
 \longmapsto-\frac1{13}\longmapsto-\frac14\longmapsto-1.
\]
The first bare gap is positive. If the earlier full inverses exist, the
fifth physical fluctuation has a zero mode. This proves the need for a
trajectory-compatible admission estimate without disproving a correctly
tuned physical trajectory.

### 6.2 Local logarithm of the actual interaction expectation

The second inseparable target is a real zero-free interpolation and a
connected local expansion for the actual
\[
 \log\langle e^{-W_k}\rangle_{M_k}
\]
on the same parameter/background domain, with the regular and
forced-activity budgets and every original/retained-source insertion
controlled. Its extensive vacuum term must be extracted explicitly.
The expansion must apply to the W_k actually generated by the physical
step, not to an arbitrarily chosen globally small Grassmann polynomial.

The current Gram bound is uniform in dimension, but the hypothesis
on the full coefficient norm is global. The exact example
\[
 \langle e^{-W}\rangle=(17/16)^V
\]
has each independent local quartic of norm 1/16, yet violates the printed
global near-one condition at V=12 while staying positive. A local
connected/logarithmic estimate must replace that unjustified inference.

Finally, retain the terminal physical normalization problem. Positivity
of the body rho_0(V) does not by itself imply a nonzero integral of the
retained polynomial E_0(V,chi). To establish C14/C18 one still needs the
full gauge-and-Berezin source/partition ratios, on the admitted critical
trajectory and with the stated physical source rescalings. The auxiliary
kernel contact determinant is not that partition function.

**Recommended next handoff:** establish the actual-output preservation of
the accretive, weighted-local, supported-analytic and complete
Grassmann/source bounds above, together with the local zero-free body
estimate. Keep the fixed-thermal Calendar symmetry interface as an
explicit parallel obstruction. Once those estimates hold for the same
step, test the unchanged C15 clauses as a whole; until then append
evidence without completion credit.

## 7. Append-only milestone note suggestions

These suggestions are route-aware input notes. They do not replace any
existing current gap, acceptance clause, route closure record or score.

- C15: The W-Oct W2 packet supplies the actual centered bare ratio-three
  gap/decay, exact physically normalized raw-Q composition with matrix
  contact covariance, complete source transport and a rooted far-determinant
  regular-family bound. Next prove actual generated quadratic and complete
  interaction/source output membership in one accretive weighted-local
  input domain. Full Activities.Valid, the local interaction logarithm and
  critical physical source normalization remain open. Zero new credit.
- C17: Bare constants are uniform in compact field and volume, while the
  actual all-level admission invariant is unproved. The exact thermal
  flat-holonomy orbit starting at -1/121 excludes automatic iteration of a
  fixed negative bare interval. Next preserve one common accretivity,
  exponential row/column, supported analytic and complete source/activity
  budget along the physical calendar. Zero new credit.
- C18: The Gaussian vacuum, matrix-contact determinant and all original
  and retained source coefficients are preserved exactly. A positive
  one-step Gaussian body and a connected far determinant estimate do not
  bound the physical normalized ratios after gauge/interaction integration.
  Next control the actual interaction logarithm and the vacuum/source
  normalization cancellation. Zero new credit.
- B08: The exact physical flat-mode recursion is 3m/(1+m), with explicit
  depth-dependent backward admissibility intervals. This is a calendar
  diagnostic, not an interacting critical-mass construction. Next show that
  the gauge-invariant Ward-defined mass trajectory lies in the same
  locality/source domain as the quantitative step. Zero new credit.
