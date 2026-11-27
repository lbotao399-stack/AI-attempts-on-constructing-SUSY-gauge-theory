# Map 1.2.0: finite Ward domains and critical conditioning

**Status: accepted after distinct scientific, implementation and integration review.**
The accepted ledger gives Wilson `403/10 = 40.3`, native original 25 and
native corners 26. Only the new Wilson B08.2.1 leaf is complete. Its
separately reviewed new theorem adds exactly `1/10`; the subdivision adds
zero accounting credit. The prior and old-evidence baseline remains
`201/5 = 40.2`. Original B08 is open, B08.2 is partial, and B08.4 is open.

Human operator: Li Botao. Proposal and implementation author: ChatGPT,
GPT-6 Astra Pro, `/root/b08_transport_closure`. The new running-domain
proof is authored separately by `/root`; both roles are internal AI
contributions. This author also implemented map 1.1.0, so this document
does not describe that implementation as independently reviewed by its
author. Accepted assessment: 27 November 2026, America/Los_Angeles.
Evidence finalization: ChatGPT, GPT-6 Astra Pro, `/root/b08_connected_mass`;
this role is separate from authorship of the credited domain theorem and
from its scientific and implementation reviews.

## 1. Why revise the uncredited fifth

The user asks for progress to 40.3. Map 1.1.0 awards whole atomic fifths;
partial B08.2 earns zero. Its complete statement combines two distinct
questions: whether the original mass prescription has usable finite
domains on the specified simultaneous coupling family, and whether the
physical determinant is conditioned sufficiently on the actual domains
used for critical tuning. The candidate theorem addresses the former
question with new cutoff-dependent interval, disk and relative-response
bounds. It leaves the physical absolute anchor and critical location
unproved.

The revision splits only this uncredited fifth. All 75 original milestone
IDs, their criteria, dependencies, weights and 225 aggregate route records
remain unchanged. All five map-1.1 B08 parts and their 15 route records
remain directly present, including the complete B08.2 parent statement.
All 655 existing evidence objects remain unchanged. No ownership, task
registry, other milestone or native score changes.

The exact input is PR166 head
[`ed2bcc35a92203f9da1ea5862642689017b81e69`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ed2bcc35a92203f9da1ea5862642689017b81e69).
The previous canonical ledger is pinned at
[`c06169ed17ecb7d848de81da17679a9935239094`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c06169ed17ecb7d848de81da17679a9935239094),
Git blob `96e842a10d61d49bfd4afbf0053baa0eb655fbe2`; its assessment blob is
`2a6eacb1dc0dfa3342c822e8299da2c5d8d4ebfd`. The complete prior snapshot is
preserved in [history/map_1_1_0](history/map_1_1_0/assessment.json), alongside
the already retained [map 1.0.0 assessment](history/map_1_0_0/assessment.json).

## 2. The retained parent and its two new atoms

B08.2 keeps its title, acceptance, scope boundary, route acceptance,
dependencies and old route states. The two new atoms are nested **inside**
that record; it becomes a non-atomic group with the same total budget.

| Record | Weight | Required statement | Current Wilson state |
|---|---:|---|---|
| B08.1 | 1/5 | Original physical prescription and complete finite response | complete |
| B08.2 | 1/5 total, no separate credit | Every unchanged original well-posedness/conditioning clause | partial |
| B08.2.1 | 1/10 | Finite physical nonvacuity on one allowed simultaneous coupling family, with usable parameter neighborhoods and relative-response control | complete, separately reviewed new theorem |
| B08.2.2 | 1/10 | Remaining physical conditioning on the actual tuning and trajectory domains | partial |
| B08.3 | 1/5 | Actual physical tuning or a quantitatively sufficient physical residual at every required regulator | partial |
| B08.4 | 1/5 | One compatible interacting trajectory with additive tuning | open |
| B08.5 | 1/5 | The critical locality/full-source domain and physical mass identification | partial |

The complete statements are stored in [ledger.json](ledger.json) and
rendered in [catalog.md](catalog.md#b08). The division preserves the
following exact scientific conjunction.

### B08.2.1: finite domains on the same simultaneous family

This atom requires actual physical normalization and nonempty regular
domains at every required cutoff, using one allowed simultaneous
coupling family. An independently shrinking weak-coupling interval at
each fixed period is insufficient. The proof must state the choice of
the common family and any exceptional set.

For the original Wilson RC, retain `t=N/3`, `3 divides N`, the signed mass
cap, periodic links, temporally antiperiodic adjoint Majorana fields, and
`g_N^2=K_0/log N` with one fixed allowed positive `K_0`. Supply a real mass
interval with an explicit positive width and relative mass conditioning
of the normalized original determinant, and a nonempty complex mass
neighborhood for all finite physical source coefficients. The proof may
use its own sufficient bounds; the particular polynomial factorization
and width formulas in the candidate theorem are not new universal
requirements of the original B08 target.

A proved equivalent physical mass prescription may supply its own
necessary domain and regularity theorem. Neither a complex disk nor a
polynomial-root argument is mandatory for that alternative.

Full clovers, complete spinor/color content, every source degree,
coincident contacts and the cubic Ward defect remain. Products of
integrated amplitudes retain two independent histories. No fixed-terminal
RC-prime condition is substituted. A regular interval need not contain a
critical mass and does not supply a physical absolute determinant anchor.

For each native route, use that route's own physical prescription and
normalized measure. Its necessary neighborhood and finite-response
control replace the Wilson-specific determinant, degree, running-coupling
formula and complex-analytic method. No unproved Wilson-to-native transfer
is credited.

### B08.2.2: the remaining actual-domain conditioning

Every remaining original B08.2 condition stays here. The normalized
physical determinant must have the scale and conditioning needed by the
chosen tuning argument on its actual mass/coupling domains, with cutoff
dependence sufficient for those uses. A reference argument must compare
the complete physical coefficients on that same law after all independent
integrals. The finite domains from B08.2.1 must be related to the actual
domain used in tuning; a denominator-selected interval alone is
insufficient.

The required physical absolute anchor is not replaced by a relative
logarithmic derivative, genericity, contact positivity, source-free
normalization or a normalized auxiliary kernel. Conversely, no arbitrary
global strip, fixed power-law lower bound, physical spectral gap,
mandatory endpoint bracket, additional C14/C15 theorem or output-coupling
coordinate is added. A proved equivalent physical prescription remains
admissible.

This atom addresses well-posedness, not critical roots or numerator signs.
Those are used, if needed, by B08.3. The original target
`N * Ward mass -> 0` remains; an exact root at every cutoff is sufficient
but not mandatory. B08.4 and B08.5 keep the compatible physical trajectory
and its full source/locality requirements.

## 3. Old facts and the genuinely new candidate theorem

PR75 already proves finite mass polynomiality, the exact Ward quotient,
complete mass marks and conditional root criteria. Attribute that work to
Claude Code (Anthropic, `claude-fable-5-2`), under Li Botao, at
[`437bce05fdfb2d49052d14d78b1ffa0555028145`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md).
The compact Ward theorem at
[`43e9be571916c970549ea327bff3f362dd98b2b1`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md)
already gives an actual nonzero determinant for every sufficiently large
fixed period and sufficiently small positive coupling depending on that
period. These are imported inputs, not new credit.

The candidate new theorem uses full nearest-neighbor Wilson support to
sharpen the exact degree at `t=N/3`:

\[
\deg_m\widehat\delta\le12N^4-2N/3-1.
\]

It uses the nontrivial entire inverse-coupling coefficient to select one
`K_0` outside a countable exceptional set that works at every sufficiently
large required period. In every signed-cap interval of length `L`, it
supplies a real nonzero interval of length at least

\[
\frac{L}{2(12N^4-2N/3)},
\]

and bounds the original normalized relative mass response there by

\[
\left|\partial_m\log|\delta|\right|
\le\frac{4(12N^4-2N/3-1)(12N^4-2N/3)}{L}
+\frac{12N^4}{1-1/2592}.
\]

It also supplies a complex mass disk of radius

\[
\frac{L}{4(18N^4-2N/3)}
\]

free of both partition and Ward-denominator zeros, retaining the complete
finite physical source hierarchy. These are new simultaneous-domain and
relative-conditioning statements if the proof and scope review accept
them. The finite algebra verifier does not prove the compact nonzero
input; that input retains its separate immutable source and reviews.

The theorem does not certify avoidance of the exceptional set by a given
numerical `K_0`, determine the determinant's physical magnitude, locate a
critical mass, supply endpoint signs, prove the original physical residual
limit or close a mass trajectory. It therefore cannot complete B08.2.2,
the retained B08.2 group or original B08.

## 4. Exact accounting and the no-new-proof comparison

The unchanged top-level B08 divisor is five and all five existing parts
keep `credit_units=1`, hence weight `1/5`. The B08.2 record alone acquires
`credit_divisor=10` and two children with `credit_units=1`. Divisors express
**absolute point weights**, not a second multiplication by the parent's
weight:

\[
\frac1{10}+\frac1{10}=\frac15,\qquad
4\cdot\frac15+2\cdot\frac1{10}=1.
\]

There are `74 + 4 + 2 = 80` atomic gates inside the same 75 milestone IDs.
Each incomplete leaf earns zero. The recursive groups only sum complete
descendant leaves and are never counted again. Completion of both children
must agree with completion of the retained B08.2 group; completion of all
original parts must agree with original B08 completion, with the required
proof/scope evidence for each complete record.

Reassessment of **old evidence alone** under this proposal still gives

\[
40+\frac15=\frac{201}{5}=40.2.
\]

Both new atoms remain incomplete in that comparison. Only acceptance of
the new B08.2.1 proof under this same revised rubric could yield

\[
\frac{201}{5}+\frac1{10}=\frac{403}{10}=40.3.
\]

The accounting-only delta is exactly zero. The prior 40-to-40.2 revision
remains explicitly retrospective and is not relabeled as new science.
The new theorem cannot receive a second credit for the previously proved
polynomiality or weak-coupling input. Native totals remain 25 and 26 on
their separately audited evidence.

## 5. Implementation and review controls

The manager extends schema 2 to recursively refined parts and map 1.2.0.
Every sum uses `Fraction`; JSON emits exact decimal numbers together with
rational metadata. The validator checks local budgets, all route
records, complete proof and scope-review references, descendant and
declared-dependency cycles, and agreement of each refined parent with its
complete children. The generated catalog displays the retained B08.2
record and both children.

Two previous maps render byte for byte from the current manager. Seven
legacy accounting tests and eight recursive accounting tests passed. The
new tests cover all 64 subsets of the six Wilson leaves, the exact
old-evidence baseline, synthetic `403/10` accounting, incomplete-leaf
zero credit, invalid budgets and cycles, missing immutable review records,
and parent/child completion mismatch. Synthetic closures in tests assert
no scientific result and never modify the ledger.

Commands:

```sh
python -I -B n1/milestones/manage.py render
python -I -B n1/milestones/manage.py check
python -I -B n1/milestones/test_refined_scoring.py
python -I -B n1/milestones/test_running_domain_scoring.py
```

The frozen proposal was first published at `review_status=pending`,
with neither new atom complete and the exact old-evidence score `201/5`.
The accepted finalization below records the actual science commit and
separately attributed analytic, scientific-conjunction, implementation
and integration reviews. Only Wilson B08.2.1 changes to complete. The
implementation author did not supply its distinct review by self-checking it.

## 6. Accepted publication and exact new credit

The complete scientific packet, its distinct reviews, and the exact
pending canonical candidate were published together at actual commit
`f93e673a00254e362fda297b2ba8ff8b993837d1`. The accepted ledger now cites those immutable objects.

| Evidence | Actual immutable file | Git blob |
|---|---|---|
| Complete domain proof | [domain/original_ward_running_domains.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f93e673a00254e362fda297b2ba8ff8b993837d1/n1/research/cliff40_20261126/15/b08_running_domain/domain/original_ward_running_domains.md) | `626d2445972c01ab453408c283616ad4609cd0c2` |
| Declared finite certificate | [domain/original_ward_running_domains_certificate.json](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f93e673a00254e362fda297b2ba8ff8b993837d1/n1/research/cliff40_20261126/15/b08_running_domain/domain/original_ward_running_domains_certificate.json) | `528a1201fe55ac14013c1f2bae921f42cc3ddeed` |
| Distinct analytic review | [signal/reviews/running_domain_review.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f93e673a00254e362fda297b2ba8ff8b993837d1/n1/research/cliff40_20261126/15/b08_running_domain/signal/reviews/running_domain_review.md) | `bab26f23de4ef93698c643c4fae920f3c44e60bd` |
| Distinct scientific scope review | [signal/reviews/scoring_scope_review.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f93e673a00254e362fda297b2ba8ff8b993837d1/n1/research/cliff40_20261126/15/b08_running_domain/signal/reviews/scoring_scope_review.md) | `c4242302c669fe3908b97d2fc23ea5dde996c43a` |
| Distinct implementation review | [reviews/scoring_implementation_review.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f93e673a00254e362fda297b2ba8ff8b993837d1/n1/research/cliff40_20261126/15/b08_running_domain/reviews/scoring_implementation_review.md) | `f4c5813baa6d381604b9e2e82d8536e19e63c7cd` |
| Distinct integration review | [signal/reviews/integration_review.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f93e673a00254e362fda297b2ba8ff8b993837d1/n1/research/cliff40_20261126/15/b08_running_domain/signal/reviews/integration_review.md) | `a263e75b7d4a357b50fe78bfd4384013019165e3` |

The exact accounting is

\[
\frac{201}{5}+\frac1{10}=\frac{403}{10}=40.3,
\qquad \text{accounting-only increment}=0.
\]

The original map-1.0 Wilson score 40 remains historical; the previous
map-1.1 and no-new-proof map-1.2 baseline both remain 201/5. The
new tenth belongs only to the newly proved simultaneous regular
domains and their explicit relative conditioning. The earlier
polynomiality, fixed-period nonvanishing and retrospective fifth
are not counted again. The separate full-current faithfulness and
polynomial absolute-response theorems receive no extra credit here.

All 655 old evidence objects, 75 original milestone records, 225
aggregate route records, five old B08 parts and 15 old part routes
are preserved. Every acceptance statement and every other new-leaf
route remains unchanged. Both native scores remain 25 and 26.
The historical snapshots, recursive manager and existing test
files are unchanged. B08.2.2 still requires the physical absolute
conditioning on the actual tuning domain; B08.3-B08.5 retain
actual tuning, a compatible interacting trajectory and the critical
source/locality requirements. No physical gap or critical-domain
claim is introduced by this finalization.
