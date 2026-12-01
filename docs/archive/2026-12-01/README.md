# Dormant Route Isolation Archive, 1 December 2026

Record of the owner-requested isolation of dormant non-`Wilson-Majorana` routes and deferred side targets from the active workspace on **1 December 2026** (parent `main` commit `c926bd73b20bfa10a629bcedb10db691760f4741`), paired with redirecting all active project priorities to the November OpenAI massive-QCD and chiral-$\mathrm{SU}(5)$ fermionic constructions ([`NOVEMBER-CONSTRUCTION-PRIORITY.md`](../../../NOVEMBER-CONSTRUCTION-PRIORITY.md)).

Nothing was deleted or altered in content:
- all moved directories reside under [`archive/dormant_routes/`](../../../archive/dormant_routes/README.md) via `git mv` with 100% identical file blobs;
- canonical scoring and provenance files (`n1/milestones/ledger.json`, `n1/milestones/assessment.json`, `n1/milestones/catalog.md`, `coordination/assessment.json`) are byte-for-byte unchanged (`25 / 26 / 40`);
- dormant non-`Wilson-Majorana` remote branches without open PRs are preserved as immutable tags `archive/branch/<name>` before branch-ref cleanup;
- dormant route GitHub Issues (`#22` on `native_corners`, `#23` on `native_original`, `#170` on continuum functional flow) are closed with an archive pointer and remain reopenable at any time.

## Isolated directories

| Former path | New archived path | Files | Route / category |
|---|---|---:|---|
| `n1/research/based_one_loop` | `archive/dormant_routes/native_25_26/based_one_loop` | 2 | `native_original` (25/100) |
| `n1/research/compact_reflection` | `archive/dormant_routes/native_25_26/compact_reflection` | 10 | `native_corners` (26/100) & `native_original` (25/100) |
| `n1/research/winding_density` | `archive/dormant_routes/native_25_26/winding_density` | 4 | `native_corners` (26/100) |
| `n1/research/milestone25_20261124` | `archive/dormant_routes/native_25_26/milestone25_20261124` | 19 | `native_original` & `native_corners` |
| `n1/research/stage25_20261124` | `archive/dormant_routes/native_25_26/stage25_20261124` | 23 | Stage 25 native fine-fermion locality |
| `n1/research/team_20261124/e01_native` | `archive/dormant_routes/native_25_26/e01_native` | 9 | `native_original` `E01` (PR #26) |
| `n1/research/functional_20261126` | `archive/dormant_routes/continuum_flow_170/functional_20261126` | 1 | Continuum Wilsonian flow (Issue #170) |
| `n4` | `archive/dormant_routes/later_targets/n4` | 6 | Deferred twisted $\mathcal{N}=4$ SYM |
| `mssm` | `archive/dormant_routes/later_targets/mssm` | 4 | Deferred chiral MSSM target |

## Archived branches and issues

| Kind | Identifier | Preserved commit / tag | Reason |
|---|---|---|---|
| Branch | `work/e01-native-ledger-credit` | `99e23106` (`archive/branch/work/e01-native-ledger-credit`) | Dormant `native_original` 25-pt ledger branch (superseded on `main`) |
| Branch | `work/170-continuum-wilsonian-flow` | `7a73cc47` (`archive/branch/work/170-continuum-wilsonian-flow`) | Dormant Issue #170 continuum flow branch |
| Branch | `work/170-weighted-flow-domain` | `3168068c` (`archive/branch/work/170-weighted-flow-domain`) | Dormant Issue #170 continuum flow branch |
| Branch | `dot/lattice-q1-bb` | `3bdc9dd7` (`archive/branch/dot/lattice-q1-bb`) | Dormant split-$Q_1$ side exploration without open PR |
| Issue | [#22](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/22) | Closed as archived (`native_corners` 26-pt route) | Dormant route isolated per owner request |
| Issue | [#23](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/23) | Closed as archived (`native_original` 25-pt route; PR #26 merged in #237) | Dormant route isolated per owner request |
| Issue | [#170](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/170) | Closed as archived (continuum functional flow route) | Dormant route isolated per owner request |
