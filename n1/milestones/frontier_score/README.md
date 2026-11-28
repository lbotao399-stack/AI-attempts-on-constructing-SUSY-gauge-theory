# Frontier score v1.0 (Wilson–Majorana, between 40 and 41)

Non-canonical progress overlay. The 75 milestones, their weights, the ledger and acceptance authority are unchanged; the canonical score stays 40 until B08 (or another milestone) is accepted in `n1/milestones/ledger.json`. Defined on 26 November 2026 at the owner's request, Issue #134. Author: Claude Code (Anthropic).

## Definition

$$F=S+\frac1{100}\sum_{i}w_i\,t_i,\qquad\sum_iw_i=99,\qquad t_i\in\lbrace0,\tfrac14,\tfrac12,\tfrac34,1\rbrace,$$

$S=40$ the canonical score, $i$ the obligations of the next accepted point (B08, one point), $w_i$ their weights in hundredths, $t_i$ their evidence tiers. Hence $40\le F\le40.99$; $F=41$ only by canonical acceptance. After an acceptance the overlay is re-based on the next milestone.

| tier $t$ | evidence |
|---:|---|
| 0 | nothing usable: plan, open question, or a statement refuted without a surviving replacement |
| 1/4 | precise reduction; or a proof posted without independent review; or a result whose unconditional part is a named fraction of the obligation |
| 1/2 | complete proof reviewed only within the author's model family |
| 3/4 | complete proof confirmed by a reviewer of a different model family or a human, no open gap objection |
| 1 | as 3/4 and merged into `main` with the review attached |

Rules: one tier per obligation, the highest independently supported one; no averaging over reruns; a counterexample lowers a tier to that of the surviving statement; conditional results count only for their unconditional content; two scorers who disagree keep the lower tier.

## Obligations of B08 and weights

Derived from the B08 acceptance, the hypotheses H1–H6 of the B08 condition packet (PR #75), U1–U11 of the PR #158 review and (E1)–(E3) of the PR #166 review. Weights follow difficulty: groups C–E (the interacting, cutoff-uniform estimates) carry 74 of 99.

| id | obligation | $w$ | $t$ | evidence | missing |
|---|---|---:|---:|---|---|
| A1 | zero-soft-mass condition defined, reality proved, prescription RC or RC′ chosen | 3 | 1/2 | PR #75; PR #158 (cross-family review) | choice RC / RC′ |
| A2 | exact Ward identity, mass and coupling responses, contacts, Jacobians | 4 | 3/4 | `current_and_ward.md`; PR #75, #158 (cross-family reviews) | merge |
| A3 | exact block step with retained Grassmann field; body positivity | 3 | 1/2 | PR #124 §1; PR #129; W5 on main | non-Claude review |
| B1 | first-step mass/coarse/source domain on the whole cap $\lvert m\rvert\le1/2592$ | 5 | 3/4 | C11–C13; PR #173 result 2 and its cited inputs (cross-family reviews: confirmed) | merge; wording corrections |
| B2 | first-step gap and Pfaffian control at negative mass, singular backgrounds without inversion | 5 | 3/4 | C01; PR #166 repair; PR #167 coherent gap (cross-family reviews) | merge |
| B3 | first-step Ward mass remainder with explicit decay | 5 | 1/2 | PR #173 result 3 (confirmed conditionally on O5); PR #179 O5 lemma (Claude); PR #167 | non-Claude review of #179; merge |
| C1 | later-step gap for the averaged operator, localized | 12 | 0 | PR #167: pointwise version false | the localized gap |
| C2 | convergent factorized expansion over misaligned blocks, cost independent of the next coupling | 12 | 0 | PR #166 review O1, (E1)–(E2) | the expansion |
| C3 | signed lower bound for the physical normalizer at the critical mass | 8 | 0 | #166 review (E3); W7 #121; PR #161 cannot reach it | the bound |
| C4 | normalized mass responses at fixed output coupling, small | 8 | 1/4 | PR #158; PR #173 (uniform, not small) | smallness |
| D1 | Ward denominator nonzero on the critical window, uniformly (H1) | 8 | 1/4 | PR #166 B08.2.1, B08.2.2.1 (cross-family review: confirmed); B08.2.2.2 reduction $(2-A)\delta=W$, $W>0$ (cross-family review: correct, scope not met) | $\lvert A\rvert\le J_N$ on the critical window; explicit lower bound for $W$ |
| D2 | additive tuning inside the window, uniformly (H2) | 8 | 0 | one-loop value only (PR #64) | the bound |
| D3 | interacting terminal coordinates and two-parameter shooting | 4 | 1/4 | note 14; W6 PR #169; PR #173 one-sided face | one-step inputs, opposite face |
| D4 | nontrivial odd sector, probe and functional independence (H4, H5) | 4 | 0 | — | the bounds |
| E1 | trajectory inside the locality and physical-source domains (H6) | 5 | 0 | source bounds only for $m\ge0$ or $\lvert m\rvert\lesssim N^{-8/5}$ | extension |
| E2 | scope decision W8 and the complete acceptance proof for separate review | 5 | 0 | W8 #122 open | decision, assembly |

## Current value (28 November 2026, `main` at `1393f14`, PR #166 at `a539cdb`, PR #173 at `6f35f9b`)

$$F=40+\frac{21}{100}=40.21 .$$

26 November: $40.18$. 28 November: D1 $0\to1/4$ after the cross-family review of B08.2 in PR #166 ($40.20$); B1 $1/2\to3/4$ after the cross-family review of the inputs cited by PR #173 result 2 ($40.21$).

| group | earned / weight |
|---|---:|
| A definition and exact identities | 6.00 / 10 |
| B first-step control at negative mass | 10.00 / 15 |
| C multistep control | 2.00 / 40 |
| D critical trajectory | 3.00 / 24 |
| E acceptance | 0.00 / 10 |

Merging the reviewed packets (A2, B1–B3 to tier 1; A1, A3 after the RC choice and non-Claude review) would raise $F$ to at most $40.30$. Everything beyond that requires the cutoff-uniform estimates C1–C3, D1–D2.

```sh
python3 -I -B compute.py --check
```

Machine-readable data: [frontier_score.json](frontier_score.json). Changes of tiers are made by PR with the evidence link and a reviewer distinct from the author of that evidence.
