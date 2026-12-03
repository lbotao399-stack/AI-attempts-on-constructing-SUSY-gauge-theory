# Continuum-existence rubric v2.0.0-draft.3

**Active for the November-to-SYM campaign; proposed, not merged, as a canonical map revision.** Target: one interacting untwisted 4d N=1 SU(2) SYM on the original Wilson–Majorana route, with complete physical sources, local positive reconstruction, four real supercharges and their algebra, and a supersymmetric vacuum in a specified sector. The target is unchanged; the order in which we measure progress is new.

The v1 scalar did not distinguish a stronger finite-cutoff identity from the first cut across a missing uniform estimate. The new primary report is a **vector of proof gates plus the next falsifiable frontier**, not a percentage toward existence. Carry forward the historical scalar separately: the pinned v1 ledger regroups to 40/100 for Wilson–Majorana, 25/100 for native original, and 26/100 for native four-corner under its scope. The later **40.48** was a separate reviewed-open **draft** [#262](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/262); it is not an integrated v2 result. No new construction credit from regrouping.

| Gate | What closes it | Pinned Wilson baseline |
|---|---|---:|
| X1: Regulator | The actual finite signed measure, complete source and contact algebra, and regulator interfaces | 40/40 |
| X2: Common massless RG history | Same-history gauge/mass/wave tuning and a uniform signed normalized massless blocking induction for physical sources | 0/11 |
| X3: Interacting UV limit | One joint fixed-volume continuum hierarchy, with normalized contacts/covariance and an interaction witness on that history | 0/12 |
| X4: Graded reconstruction | Joint volume limit, selected sector, native graded OS for positive-time supported tests, controlled contacts separately, and spacetime reconstruction | 0/8 |
| X5: SUSY Ward hierarchy | Normalized renormalized Ward, stress and multi-current identities with all contacts on X3 | 0/14 |
| X6: Physical SUSY algebra | Joint charge domain, physical translations and desired vacuum on the same X4/X5 theory | 0/15 |

These are **marginal coverage counts** on a pinned ledger, not claims of dependent gate closure. Positive proof-gate closure also requires closed prerequisites and a common history; X4 and X5 can be pursued in parallel. No mixing routes, boundary prescriptions, or unrelated subsequences. X1 includes only finite results; its completion gives no continuum charge credit. The crosswalk preserves every v1 predicate and weight in this first migration. Native routes get the same historic recomputation, not transferred Wilson evidence. The effective research priority is **X2a/X2b**: the unsigned finite gauge axis and exact free blocking are useful scoped inputs, but do not supply the signed interacting mass response or the uniform joint induction.

## X4 after the fixed-plane contact obstruction

The mandated supplier is now native: original Wilson–Majorana transfer gives a finite positive Gram for supported mixed-parity tests, and a clover block can touch the near plane at gauge endpoints. A literal fermion collision on the fixed plane can instead give a **negative determinant even for even tests**; its contact is not the positive-time transfer limit. See the [exact obstruction](../finite_interfaces/literal_fixed_slice_contact_obstruction.md) and [near-cut extension](../finite_interfaces/near_cut_electric_clover_gram.md). Take the common UV/volume limit on the usual positive-time supported graded test family. Treat any needed boundary extension as a separate contact-controlled statement, not as positivity of the literal fixed-slice algebra. An auxiliary normalized comparison is still available if useful, not a required step on this route. X4 as a continuum gate is open.

## X3: distinguish a convergent gauge sector from a nontrivial SYM witness

On the stated cofinal isotropic torus sequence, the strict subpole bounds of #53 imply superpolynomial vanishing for [separated words with a local odd source slot](../continuum/x3_subpole_odd_source_cauchy.md), even after fixed polynomial field rescalings. The proof uses decay of the original inverse on the good event and undivided complementary coefficients on its exceptional set; it does not silently change to a massive positive comparison. Such convergence earns no credit toward nontrivial propagation of a gluino-bearing local operator or supercurrent. On the intended massless trajectory, track an explicit nonzero renormalized odd norm at positive physical separation; contacts, weak plaquette normalization, or a positive Gram that vanishes in the limit are not substitutes. The [positive-side extension](../continuum/x3_b08_full_tube_odd_source_vanishing.md) yields the necessary cutoff condition \(\liminf(-\beta_Nm_N)\ge b_{\rm pole}\) for a nonzero separated odd limit along the compatible family. This does not exclude the broader original B08 cap, which allows a negative bare mass of order \(1/\beta_N\). It is not a sufficient criterion and does not constrain an incompatible-cutoff-only construction.


### Diagnostic only: growing regulator clocks

The [native odd clock estimate](../rg/ODD_NATIVE_GROWING_AP_CLOCK_SUPPLIER.md) has positive equal-time mass and uniform lower propagation for a gauge-polynomial odd packet through a growing \(o(N)\) clock on the small-real-mass near-pole strip, with actual AP closure. This is no longer merely a fixed-cutoff nonzero matrix element. It does not certify the tuned critical mass, the actual \(N/3\) norm uniformly, or localized odd propagation at positive physical separation. The packet's support grows slowly in lattice units, and the shorter physical clock shrinks to zero, so it is not a counterexample to the strict-subpole separated bound. Record as a research receipt below X3, with no scoring or gate change.

## How an improvement is recorded

Record `open → finite/conditional → uniform on target → closed` for each *named* frontier item. This is ordinal evidence, never added as points. “Uniform on target” requires a proved estimate with the actual domain, scales, complete source family and normalization, including missing complements; “closed” additionally needs independent scope review and dependencies. A contradiction can lower a status. Finite checks, repackaging, or an upstream SU(5)/QCD result without verified hypotheses do not move a frontier item. Distinguish algebra checks from calibration on the original measure. Example: a positive auxiliary Gram transfers only after comparing both unnormalized marks and denominators on the actual signed scale, with errors tending to zero on the same original source hierarchy.

A transition receipt pins the route and commit, prior/new stage and status, precise proved claim, proof/replay, separately attributed audit, and first open estimate. The receipt also records any formal accepted-score delta on the same map, separately from the frontier transition. Do not count the same improvement twice.

## How the rubric evolves

At a meaningful proof advance or an obstruction that changes the proof architecture, inspect whether the existing predicates still describe the shortest valid route to the fixed target. Do not change versions merely because a branch produces results. Evidence updates are receipts, not version changes. Refine an overbroad gate by splitting it and preserving its budget. Replace an invalid condition only with a justified sufficient replacement, keep the falsified condition in the obstruction history, and add a mapping plus independently audited before/after assessment for **all** routes. A material criterion, dependency or weight change gets a new version; rate both versions on the same frozen evidence first and label the bookkeeping delta separately from new proof credit. Keep main-only and reviewed-open provenance separate. Neither totals nor future score gains carry across versions by conversion. Submit canonical changes through the existing milestone revision workflow, not by editing numbers.

`crosswalk.json` is the immutable baseline for this revision; `check_crosswalk.py` recomputes it from the pinned v1 ledger. See `revisions.md` for the migration.
