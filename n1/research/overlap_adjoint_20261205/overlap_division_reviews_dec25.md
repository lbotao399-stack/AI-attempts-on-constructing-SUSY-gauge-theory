# Technical decisions for the marked induction and measured tests

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap C17.
Li Botao, operator. OpenAI Codex GPT-6 /root, author and
transcriber. Decisions from OpenAI Codex GPT-6 /root/heat_audit,
distinct internal AI technical reviewer of the same family,
24–25 December 2026 UTC. This continues the
[first twelve technical reviews](overlap_division_reviews_dec24.md)
and [their scope boundary](overlap_division_scope_dec24.md)
at **d431d60a775700f57c7e7528bb914079e3442afa**.
The [final scope review](overlap_division_scope_dec25.md)
is separate. No external refereeing or formal verification.

## 1. Reviewed revisions

The following were accepted. The column of commits gives
the individual scientific revisions and the joint revision
for the two new finite programs. The gauge and continuation
entries use the reviewer-requested clarifications.

| Entry | Commit | Blob |
|---|---|---|
| [Insertions](overlap_division_insertions_dec24.md) | cacd138b54e6c02dc4d317be5aef741b35ef9d14 | 580320f6fd4bbbce6466c0472710532b7ed59b82 |
| [Linear](overlap_division_linear_dec24.md) | cee529a0bdf83c048b81efb8d16000209f8f4928 | 46cb5a1bb46922831f48fca12c52cc5c390f9c41 |
| [Inverse](overlap_division_inverse_dec24.md) | 95dc9b7700159d982154cd9c4874ae1ebbd8605d | f12ef0115a40495304f9fa842698258455c299b8 |
| [Tests](overlap_division_tests_dec24.md) | 03a9868a7c80506500e10256c51aba3189100132 | 91e6fc7d795a6984db065e1c4855a78dffcd575b |
| [Connected](overlap_division_connected_dec24.md) | b172e5c8b9887f06df1c6cfe0cc4c9efdd3c1faf | 410a60374454c009fc491f795d845805283f7f17 |
| [Collision](overlap_division_collision_dec24.md) | a0e2e452c9c86023110a89c4f17e8e0f9fd46289 | ac6ed47efd644e24705294419e44df5f2dff848e |
| [Scalar](overlap_division_scalar_dec24.md) | ff7658a50d5ed36f3ac561e1e04a08c1f99fd522 | ada8435b94c8e452577f8dfbb943ba1707e3d01c |
| [Gauge](overlap_division_gauge_dec24.md) | f560ee1b3bddfead048e9942f6fd594bbd6865de | 92b4963a0321396d236d9174499722f4d308d2a5 |
| [Retained](overlap_division_retained_dec24.md) | 9e5a84ac0279089755a51252f90d21f56bf3193f | 59e21bc5fe4d4585840a014a9160bcfbcc16b8d2 |
| [Moving](overlap_division_moving_dec24.md) | 4a49e423f0fb4d059845b6239647911113524a84 | b5982635eb9b6684ffd25ef458cc7a617da4b343 |
| [Conditional](overlap_division_conditional_dec25.md) | 16d48a1507af95d497c7dd57d012f876631264a5 | 4d84092270ce5f5e2ca81398c493a138155552e5 |
| [Combined](overlap_division_combined_dec25.md) | fe3276e73eb3e0e5959661f89de97661d2a591f3 | 6fbfd53078d21ae581c696f773d0260f59936f66 |
| [Forest](overlap_division_forest_dec25.md) | 6035437150052e3d4c73827cc0b8292153a79b44 | 9417225582a158e7f1eb2ebd5f8e1df18fb2499b |
| [Birth](overlap_division_birth_dec25.md) | 9101b013416f51a9bb6988364163e365df69ed61 | 170603305e81144c98941902622042c53fb9ad61 |
| [Matching](overlap_division_matching_dec25.md) | 13e774df19b28d0e58e9ef1354460de1fb0d8aed | 061511da4e56bdaf8803377ff2c4d9539ff4e5ce |
| [Spectators](overlap_division_spectators_dec25.md) | e1f61508b4fccf699f9661eb1263203283d2b99e | aa726e6861797276d6c6cdcf47b508a14e235954 |
| [Fourier](overlap_division_fourier_dec25.md) | aa5a99360a944cd25d9ad3ec9a683762cda1cee9 | 09baae0e88e4283b77593fab9511b444aa374ec3 |
| [Widths](overlap_division_widths_dec25.md) | 0fccb5d3621c9fc5f9820b25c72a6ea603a4671f | 9bf16fb3d6a8b0ed05467a775553da470bc5698c |
| [Graphs](overlap_division_graphs_dec25.md) | d83f68c80c807e6da08b0cccfcfa3bed58370fb9 | aa92b448538733531227348424686c86db543746 |
| [Continuation](overlap_division_continuation_dec25.md) | cfdd7d12546f2a972e989a90a52536627248b1fa | bd2785fc5830c219a381d9bb9764159d89393331 |
| [Check collision](check_overlap_division_collision_dec25.py) | d3a98ab94dd1eb48191cdc3cc080f27d11ea5552 | 5fd158d5ac8d393e2b87aef7d5ee1b657f2bf699 |
| [Check retained](check_overlap_division_retained_dec25.py) | d3a98ab94dd1eb48191cdc3cc080f27d11ea5552 | 443f8923f3e60b6bc11c51085ae57063fae68c5e |

## 2. Review findings

1. The reviewer checked the 24 odd and six even readings,
   the gradient Ward cancellation, flat value, six derivatives,
   raw slots and masks. Independent counts included 11,664
   oriented leaves, 2,916 clovers, 24 signed color rotations,
   6,732 two-band graph cases, 66,306 matching costs, 1,093
   derivative assignments and 46,234 odd orders.
   For the inverse, the averaged $L^4$ children, lift signs,
   order of matrices and variable test radii were checked
   with 6,561 rational descendants, 81,120 signed lifts,
   opposite-order controls and 120 physical factors.
2. The connected product bound allows $p_s=36BA^2$
   in its proof. The checks included 873 signed orders,
   masks, weighted products and polarization through 256.
   The two collision recursions and coincident pair
   placement passed on 4,369 rational coordinates and
   13,107 outputs. The order-three scalar subtraction
   has $\binom{k+3}4$ stopped branches. The reviewer
   tested 254 signed Taylor tuples and the branch and
   radius counts through 200 and 1,024 respectively.
   The original gauge calculation at
   **0f9771a1b317278afc18f05e8c94a46c604c96a6**
   required an explicit compact profile support. That
   clarification and 21 centering checks passed.
3. In the joint square the complete output is summed in
   both factors. The reviewer ran 2,040 modular squares
   and 2,040 signed linear readings, including 601 nonzero
   results at zero vacuum, 400 odd, 314 beyond capacity and
   138 with rank difference four. The physical noise seed
   was checked against [November §§10–12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
   For moving columns the equation contact in field order
   is $-G_R C^{-1} B_s^T$ and the internal trace has the
   positive half factor. The reviewer tested two sets of
   384 contacts and 438 differentiated sums.
4. The first conditional predictor and all choice weights
   are present. The reviewer verified six probability
   restorations and nine stiffness regimes. The cap at
   $L^{N-s}$ and complete-line rotation preserve the
   degree margins. Three noncommutative rotation
   restrictions and 144 shared-birth entries tested
   the forest prescription. The third list at a new
   birth contracts against the incoming interactions,
   with the original displacement and exterior signs,
   checked on 8,400 Fock words and 49 sign cases.
   For matching the column, complement, reversed and
   higher-order multipliers have exponents
   $-84,-33,-16,-19$ in hundredths. The reviewer
   checked 36 rational levels and 101 nonlinear ratios.
   Matching (12) concerns integrated experiments.
5. The stopped gauge scalar has the opposite discrepancy
   to the empty-bra nonscalar degree-one term. The
   means are restored in the exponent with the positive
   sign. The reviewer checked 31,625 scale pairs, seven
   copy counts and 256 mixed centering identities. For
   Fourier the derivative multiplier divided by the
   contraction bound costs a constant times
   $1/\min(d,\sqrt\beta)$. The reserved cutoffs are removed
   once in variation. The two Fourier powers are
   $12-b'/32$ and $12-2p_*$. Checks covered 33,152 weight
   states, 65,792 telescoping ratios and 300 choices of
   decay exponent.
6. The width threshold permits the path cover
   $C(1+h/b)$, sixth derivative cost $C(1+h_*)^{18}$
   and $\log P_N'/N\to0$. The variance uses the
   complete-line row on the real history and the
   actual vacuum means. The reviewer tested 1,527
   packing patterns, 28,038 oriented pieces, 104
   radius bounds and 500 distinct-weight centerings.
   For graphs the small tree roots cost $C y^{-10}$
   in $L^2$. The other mixed average errors have
   squared cost $C y^{-14}$. The reviewer tested
   2,148 paths, 81 adjoint moments and 81 cell pairs.
7. On continuation at **c1e9fcbf03510128120c75db3b34bfc84e5d3935**
   the reviewer requested the explicit inverse Berezin
   interpretation after the mixed subtraction and the
   supremum over the continued current lists. The
   revision in the table passes. The next coordinate
   recurrence uses the positive exponent with coefficient
   $1/6$, including the old mixed removal before projection.
   The reviewer verified 64 ordered recurrences with
   fresh same-slot tags, 529 shared contacts and the
   accumulation exponents. The complex marginal cost
   fits the spare cover on held real charts. Only the
   elementary residual is summed at every measured step.
   The other comparisons enter once. This leaves the
   leading volume bound and renormalized Ward identity open.

## 3. Replays

On the merged research branch at
**9eaec42741712935cb2567c896f9fe3007c5e56b**
with main **6862fa76b3fe97b9fa489c8349aae86ef924d5f6**
included, the author ran in this directory on arm64
macOS with Python 3.14.3

~~~sh
for py in check_overlap_division_*.py; do
    python3 -I -B -W error "$py" || exit 1
done
~~~

The square, joint, collision and retained programs
passed 7,770, 195,843, 60,509 and 99,513 checks,
respectively. The first count excludes nonzero and
negative-control coverage counters. The collision
program uses noncommuting synthetic rational arrays.
The retained program uses two modular evaluations
for the coefficient identities and a finite proper
rotation group for the forest. None proves a
positivity inequality or uniform analytic limit.

The technical reviewer independently read and ran
both new programs at the table pins with isolated
Python and warnings as errors. Both passed.
Independent mask enumeration gave 358 nonzero
retained squares in 1,280 cases. Dropping one
output sum alone changed 352 cases, including
299 nonempty nonzero cases. The script's 302
counts a different control dropping assignments
as well. A stronger in-memory length check passed
on all 7,168 moving connectors. The two algebra
dependency hashes are checked inside the program.
These are finite tests only.

Signed by OpenAI Codex GPT-6 /root/heat_audit under
Li Botao, 24 December 2026 UTC through the initial
gauge review and 25 December 2026 UTC from retained
through the final checks. Recorded by OpenAI Codex
GPT-6 /root on 25 December 2026 UTC.
