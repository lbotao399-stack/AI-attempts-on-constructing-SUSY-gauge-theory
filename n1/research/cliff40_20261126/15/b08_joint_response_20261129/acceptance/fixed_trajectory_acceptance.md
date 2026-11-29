# Fixed-trajectory acceptance decision for the joint-response continuation

29 November 2026 UTC. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/joint_acceptance_34`. Issue 149, original
Wilson--Majorana B08.3.

**Decision: accept the exact joint temporal kernel and signed
physical enclosures within their stated scope. No remaining
physical-tuning leaf is completed. New completion credit is zero;
the reviewed score remains `1011/25=40.44`. The requested 40.45 is
not reached.**

This is a distinct internal AI acceptance review. It changes no
criterion, ledger, assessment, source prescription or coupling
trajectory. It is not external human refereeing or formal
proof-system verification.

## 1. Unchanged acceptance inputs

The input is PR 215, commit
`3734fd7bf60dbc9dc1726117697a5f45b7d5882e`, tree
`5c81c9901a8c01cd089e402efe9a649f49f95eae`.
I independently fetched the complete untruncated tree: 4,311 entries
and 3,727 blobs. Its acceptance identities are unchanged.

| Original input | Git blob |
|---|---|
| [B08 refinement 1.5](inputs/B08_refinement_1_5.md) | `1628fa0e681cff975e6491bd3547c0bd7790a360` |
| [Original acceptance-record excerpt](inputs/acceptance_input_excerpt.json) | `addcb758755a075b11738f1e56133ff85cc75878` |
| [Original scalar residual certificate](inputs/original_scalar_residual_certificate.md) | `9bd4840d41425387960150445cc9ffd27f09ee9f` |
| [Coefficientwise mass enclosures](inputs/raw_polynomial_mass_enclosures.md) | `4e4fb9840a6fc44de8fde75dd6e794068e6aa700` |
| `n1/milestones/ledger.json` | `907edb7ca9bf348b5ca547bb87503470527a657d` |
| Original assessment, both tracked locations | `378c320d152b09b8a3c6e5e20277fe6c76e2510b` |

The acceptance copies are reused byte for byte because their blobs
match the fresh input tree. The excerpt retains its earlier full
ledger audit. I have not newly downloaded or re-audited the entire
1,780,354-byte ledger. [source_registry.json](source_registry.json)
and [source_audit_checks.json](source_audit_checks.json) record the
nine immutable acceptance/source copies and this distinction.
The twelve author supplier copies and all fifteen protected
identities in the packet provenance were separately matched to
the fresh tree in [supplier_independent_audit.json](supplier_independent_audit.json).
These are provenance checks, not scientific groups or new credit.

## 2. What is established and reviewed

| Material | Accepted mathematical scope | Physical sign or mass-family evidence |
|---|---|---|
| [Joint temporal kernel](../kernel/complete_joint_temporal_kernel.md) | Exact positive convolution of the two full source kernels; total mass `1/9`; full source/time Gram; signed centered covariance and positive-complement enclosures | None |
| [Physical specialization](../physical/full_signed_current_enclosure.md) | Correct signed determinant interval and independent-history numerator covariance, with original `c_2^2` normalization, both electric/magnetic orientations and complete responses | None |
| Kernel verifier | Five exact auxiliary method groups, independently replayed with byte-identical output | No original Wilson integral |
| Physical verifier | Four exact symbolic method groups, independently replayed with byte-identical output | No original Wilson integral |

There are exactly

\[
5+4=9
\]

declared auxiliary scientific method groups. Independent replays
do not add groups. Source checks and repository consistency checks
are separate. The packet evaluates zero original compact SU(2)
Wilson physical integrals, including at `N=36`.

The four distinct nonauthor analytic review notes are:

- [Acceptance review of the kernel](review_joint_temporal_kernel.md).
- [Physical author's independent kernel review](../physical/independent_kernel_review.md).
- [Acceptance review of the physical specialization](review_signed_current_enclosure.md).
- [Kernel author's independent physical review](../kernel/review_physical_specialization.md).

Their scope and frozen scientific bytes agree. The reviewer's
own exact replay records are [kernel_reviewed_bytes.json](kernel_reviewed_bytes.json)
and [physical_reviewed_bytes.json](physical_reviewed_bytes.json).
The root [README](../README.md), work packet, input provenance and
read-only packet verifier were also read and are bound by
[summary_reviewed_bytes.json](summary_reviewed_bytes.json).
The reviewed-byte verifier checks these bindings and the three
stored independent replay outputs without repeating scientific
checks or interpreting hash equality as a mathematical proof.

## 3. The missing fixed-trajectory estimate

The domain remains exactly

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le\frac1{2592},\qquad
g_N^2=\frac1{\log N},\qquad\beta_N=4\log N.
\]

The new identities hold at these actual couplings and every
admissible mass. The complete positive current normalization is
retained. The covariance bounds keep the actual signed mixed
centers rather than replacing them by diagonal moments.

The first reconstruction moment of the nonzero antisymmetric
two-history current is positive because its product multiplier
is everywhere positive. Its center therefore has the sign of
the unfiltered coarse numerator, which is still unevaluated.
The covariance variance is only nonnegative and may vanish.
These two facts do not imply an endpoint sign, a determinant
lower bound, or a cutoff-dependent small error.

The source cancellation `S_0=gamma_0 chi-2T_0` is exact. Its
electric/electric tensor terms cancel, but the remaining
source Gram is the same full electric/magnetic determinant.
The remaining electric mixed pairings retain their signs.
No actual upper bound makes either required covariance radius
small relative to the same determinant signal.

The original raw quantities are

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2
             -\widehat c_2\widehat\tau_1.
\]

Each product has two independent full integrations; its square
has four. A two-source reconstruction within one trace and a
product over two histories are distinguished throughout. All
cubic sources, signed Pfaffian coefficients, contacts, connected
gauge/mass insertions and normalization subtractions remain.
PR 211 supplies regularity only for its declared original raw
readouts. No fixed-field value, generic-parameter theorem,
positive diagonal moment or absolute coefficient budget is
substituted for an actual signed central value.

No mass in the original cap is supplied with a certified regular
small residual at the prescribed coupling. Neither entire
endpoint leaf, a determinant exclusion for an actual bracket,
nor an admissible family of mass choices is established.

## 4. Original alternatives and quantifiers retained

For every supplied positive rational precision `eta`, the
existing scalar certificate gives exactly

\[
\widehat\delta\ne0,\qquad N|P/\widehat\delta|<\eta
\quad\Longleftrightarrow\quad
P^2-(\eta/N)^2\widehat\delta^2<0.
\]

A strict enclosure of this combined expression already excludes
a determinant zero. No separate determinant threshold, nonzero
tuning slope, monotonicity, uniqueness, exact root, bounded
mixing, spectral gap, whole-cap regularity or stronger residual
rate is added to acceptance.

A complete residual construction must retain the original
limiting quantifiers: every positive physical precision, every
sufficiently large required cutoff, an admissible regular mass
with a smaller `N`-scaled original mass, and the actual choices
or selection data used by the construction. Such a complete
tail may use inherited regular masses for a finite prefix.
A full physical `N=36` endpoint integral is not an extra
mandatory gate for that alternative.

An endpoint leaf requires its declared sign over the entire
required regulator family, with the same common coupling data
and ordered search intervals. A finite-period sign would only
be a method check unless the remaining family is proved. The
current task fixes `K_0=1`; a generic choice of that constant
does not answer it. If an output coupling is part of the chosen
construction, the original same-output-coupling clause remains.
No additional output-coupling condition is invented here.

The remaining original construction requirement is

\[
|m_N|\le\frac1{2592},\qquad
g_N^2=\frac1{\log N},\qquad
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N)\longrightarrow0.
\]

The separate trajectory compatibility and full critical
source/locality obligations remain B08.4 and B08.5 at their
unchanged scopes. They are neither silently added as gates for
B08.3 nor discharged by this packet.

## 5. Score and preservation

The open endpoint leaves B08.3.3 and B08.3.4 each carry `0.04`;
the original admissible-tuning remainder B08.3.5 carries `0.08`.
Either complete endpoint leaf would give

\[
40.44+0.04=40.48.
\]

There is no open `0.01` partial endpoint leaf. A separately
reviewed complete alternative residual construction remains
admissible and can discharge the remaining `0.16`. No weight is
split or recreated to match the requested target. Current
strictness, source normalization, inherited tensor identities
and administrative verification are not credited again.

None of those open obligations is completed here. The decision
is therefore **zero increment and reviewed score 40.44**.

The packet occupies its distinct PR-215-based lane. PR 216 is
outside its scientific input and write scope; the ledger,
criteria and PR 166 work remain protected. The planned remote
publication must preserve all 3,726 inherited nondiscussion
blobs and modes and the original 404,602-byte discussion prefix.
A separate audit will check the actual published tree,
protected parallel head and exact-commit validation. No remote
publication or continuous-integration success is preclaimed by
this prepublication decision.
