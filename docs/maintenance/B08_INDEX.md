# B08 evidence index (Wilson–Majorana)

Maintenance index for MT-01 and MT-03 of [README.md](README.md). Observed 2026-11-28T14:15Z. One row per B08 obligation, with the authoritative proof, its reviews and the open objection. This file awards no credit, changes no status and replaces no Issue. Paths below `P/` are relative to `n1/research/cliff40_20261126/15/`.

## 1. Score scales

| scale | value | where | status |
|---|---:|---|---|
| canonical ledger, map 1.0.0 | 40 | `main` `1393f14`, `n1/milestones/ledger.json` | canonical |
| B08 refinement map 1.4.0 (B08 split into five parts and leaves) | 40.42 = 2021/50 | PR #166 `a539cdb`, `n1/milestones/assessment.json` | open PR, same-family reviews; 40.34 if objection O1 of the cross-family review below is upheld |
| frontier overlay v1.0 (16 obligations, tiers 0–1) | 40.21 | PR #175 `99be69e`, `n1/milestones/frontier_score/` | open PR, non-canonical |
| exploration rubric v1.0 | not a ledger score | `main`, `n1/milestones/exploration_rubric/` | process |

The three numbers measure different things and are not added: 40.42 counts complete map-1.4.0 leaves at their declared weights, 40.21 counts evidence tiers of the full B08 acceptance. Only the canonical ledger changes the route score.

## 2. Map 1.4.0 leaves (PR #166 `a539cdb`)

| leaf | weight | Wilson status | authoritative proof | reviews | open objection |
|---|---:|---|---|---|---|
| B08.1 | 1/5 | complete (recognition) | `n1/research/team_20261124/b08/README.md` §§1–3 @`437bce0`; `n1/research/stage30_20261124/wilson/ward/current_and_ward.md` §§5–7 @`8dacbdc` | PR #75 (ChatGPT scope review, corrections at `437bce0`), PR #158 (Claude review): cross-family | RC / RC′ choice (frontier A1) |
| B08.2.1 | 1/10 | complete | `P/b08_running_domain/domain/original_ward_running_domains.md` @`f93e673` | same-family; [cross-family 2026-11-28](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/166#issuecomment-7237769608): confirmed with corrections | imported inputs G1, G2 same-family only |
| B08.2.2.1 | 1/50 | complete | `P/b08_theta_interface_control/scope/absolute_original_determinant_anchor.md` @`5e00d7b` | same-family; [cross-family 2026-11-28](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/166#issuecomment-7237770736): confirmed | — |
| B08.2.2.2 | 4/50 | complete | `P/b08_physical_conditioning_20261128/conditioning/constructive_complete_physical_conditioning.md` @`adc1a82` | same-family; [cross-family 2026-11-28](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/166#issuecomment-7237771608): scope not met | O1: $(2-A)\delta=W$, margin equals $\lvert A\rvert\le J$; no bound on $A$ at the tuned point |
| B08.3.1 | 1/100 | complete (recognition) | `P/b08_actual_tuning_20261128/tuning/original_ward_common_zero_geometry.md` @`1f014a7` | same-family | — |
| B08.3.2 | 1/100 | complete (recognition) | `P/b08_electric_response_20261128/physical/original_electric_magnetic_derivative_gram.md` @`1f014a7` | same-family | — |
| B08.3.3 | 5/100 | open | — (work in `P/b08_physical_sign_search_20261128/`) | — | negative-side numerator sign |
| B08.3.4 | 5/100 | open | — (same) | — | positive-side numerator sign |
| B08.3.5 | 8/100 | open | — (`P/b08_actual_admissibility_20261128/`) | — | admissible root or residual witnesses |
| B08.4 | 1/5 | open | — | — | compatible trajectory, additive tuning |
| B08.5 | 1/5 | partial (zero credit) | — | — | critical locality/source domain |

## 3. Frontier obligations (PR #175) and their sources

| id | leaf | proof location | PR, head | review state |
|---|---|---|---|---|
| A1 | B08.1 | `n1/research/team_20261124/b08/` | #75 `f88b6b4`, #158 `9e1e190` | cross-family confirmed; RC/RC′ undecided |
| A2 | B08.1 | `n1/research/stage30_20261124/wilson/ward/current_and_ward.md` | `main`; #75, #158 | cross-family confirmed; unmerged parts |
| A3 | — | `n1/research/october_recovery_20261125/ROUTE.md` §1 | #124 `4ef53f8`, #129 `97bcb62` | Claude-authored; non-Claude review missing |
| B1 | B08.2.1 input | `n1/research/cliff40_20261126/16/mass_response/joint_mass_coarse_domain.md` | #173 `6f35f9b` | cross-family confirmed, cited inputs included ([2026-11-28](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/173#issuecomment-7240733146)); wording corrections |
| B2 | — | C01 on `main`; #166 inverse-free repair; #167 coherent gap | #166, #167 `4554ba9` | cross-family confirmed |
| B3 | — | `n1/research/cliff40_20261126/16/ward_mass_tail/ward_mass_tail.md` | #173 `6f35f9b`; #167; #179 `57476c8` (O5 lemma) | cross-family confirmed conditionally on O5; O5 lemma (Claude) awaits non-Claude review |
| C1–C3 | B08.4, B08.5 | — | — | open |
| C4 | B08.3 | #158 response formulas; #173 (25) | #158, #173 | uniform, not small |
| D1 | B08.2.2.2 | `P/b08_physical_conditioning_20261128/` | #166 `a539cdb` | reduction correct, scope not met |
| D2 | B08.4 | one-loop value only | #64 | open |
| D3 | B08.4 | note 14; W6 | #124, #169 `6cc8ede`, #173 | conditional |
| D4, E1, E2 | B08.5 | — | — | open |

## 4. Open PRs carrying B08 material

| PR | head | files | content for B08 | state |
|---:|---|---:|---|---|
| #75 | `f88b6b4` | 7 | condition RC, RC′, mass convexity (Claude) | ChatGPT scope review, corrections applied |
| #158 | `9e1e190` | 31 | physical Ward response, curvature jets | cross-family reviewed |
| #161 | `47d2c5d` | 7 | signed Wilson source bounds at negative mass (liukn-thp) | open |
| #163 | `b3875a7` | 319 | replayed Ward/Pfaffian/defect evidence (guoshaoyang-pku) | supplier; per-claim index requested |
| #166 | `a539cdb` | 2055 | map 1.4.0 and all B08 leaves above | same-family accepted; cross-family objection O1 |
| #167 | `4554ba9` | 61 | Ward remainders, coherent gap | cross-family reviewed |
| #169 | `6cc8ede` | 9 | W6 coupled reset, two-parameter shooting | conditional |
| #173 | `6f35f9b` | 45 | first-step domain, Ward mass tail, one-sided face | result 2 and its inputs cross-family confirmed; result 3 conditional on O5 |
| #175 | `99be69e` | 3 | frontier overlay | non-canonical |
| #179 | `57476c8` | 2 | per-family cover lemma for #173 result 3 (O5), stacked on #173 | awaiting non-Claude review |

Live PR, stack and branch data: [health.py](health.py) and its dated output in [health/](health/).
