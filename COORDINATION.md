# Research coordination · 科研协作入口

> Generated from `coordination/project.json`, `assessment.json`, and `tasks.json`.
> 修改数据后运行 `python -I -B coordination/manage.py render`；live owner / task state 以 GitHub Issues 为准。

[Contributor guide / 加入指南](CONTRIBUTING.md) · [Agent instructions](AGENTS.md) · [Live tasks / 领取任务](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues) · [Research record](AGENT-DISCUSSION.md)

## Scientific target · 共同目标

One nontrivial interacting untwisted four-dimensional N=1 SU(2) supersymmetric Yang–Mills theory, with the complete physical source hierarchy, positive local spacetime reconstruction, all four real supercharges and their algebra on a common dense domain, and a supersymmetric vacuum in a specified sector.

Controlled restoration with a proved SUSY error is allowed. 保留原有记号、normalization 和完整物理 source family。
每条 regulator route 独立证明；任务交付、PR 合并、有限计算通过都不自动完成 scientific milestone。

## Baseline and evidence · 基线与证据

Snapshot date: **2026-11-24**. 这里记录可复核快照，不冒充实时科研评分。

- Observed `main`: [`e369aa13006958f7e156467b556666ae04b7051a`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e369aa13006958f7e156467b556666ae04b7051a).
- Milestone assessment used `main`: [`7c62ba71c9e4894236129c370281db5d34cac63b`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7c62ba71c9e4894236129c370281db5d34cac63b).
- Milestone ledger: [PR #8](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/8), pin [`e82670eaaf1b004d1687534df7379503668b00fb`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e82670eaaf1b004d1687534df7379503668b00fb).
- Proof packet pin: [`060bbb817a775fdffec43e2393f6dc53f626bba1`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/060bbb817a775fdffec43e2393f6dc53f626bba1).
- Canonical scientific sources: [assessment](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/assessment.json) · [milestone catalog](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md) · [acceptance workflow](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/workflow.md) · [known obstructions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/obstructions.md).

**快照中的 observed `main` 与评分所用 `main` 不同；新增研究尚未在这个 pinned assessment 中重新评分。** 更新协调文件不改变 scientific score。
The local assessment file is an exact copy of the pinned source blob; it is not a new ledger.

| Route | Scope | Main + reviewed PR evidence at assessment | Assessed main only |
|---|---|---:|---:|
| Native original | Fundamental-admissible compact measure, original based-plaquette gauge action, native blocked adjoint gluino. | 25/100 | 20/100 |
| Native four-corner | Four-corner gauge-action variant with native fermion geometry and its own normalized measure. | 26/100 | 21/100 |
| Wilson–Majorana | Ordinary Wilson gauge action with one Wilson adjoint Majorana field, stated temporal boundary conditions; the interacting mass trajectory remains open. | 40/100 | 0/100 |

Map **1.0.0**, **75 milestones**. Points weight proof obligations; they are not probabilities or time estimates.

## Task queue · 可领取任务

Priority 1 is the first wave; 2–3 are queued extensions. 每个 issue 只有一位 human owner，可使用多个明确署名的 AI agents。
领取前检查 issue assignees 和最新 comments；已有 owner 时先作为 reviewer 或协商拆分。这里不复制容易过期的 owner/status。

| Priority | Task / live issue | Route · milestone | Entry task |
|---:|---|---|---|
| 1 | [#9](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/9) 新人复现 / Reproduce a pinned certificate (`replay-baseline`) | coordination | Yes / 可入门 |
| 1 | [#10](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/10) 基线核对 / Audit main and research PRs (`audit-baseline`) | coordination | Research / 需背景 |
| 1 | [#11](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/11) C07：完整 quartic covariance 的 pair-separation audit (`C07-wilson`) | wilson_majorana · [C07](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#c07) | Research / 需背景 |
| 1 | [#12](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/12) C11：重复 gauge reference 与 thin-path obstruction (`C11-wilson`) | wilson_majorana · [C11](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#c11) | Research / 需背景 |
| 1 | [#14](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/14) C14：hierarchical source 与 mass-domain audit (`C14-wilson`) | wilson_majorana · [C14](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#c14) | Research / 需背景 |
| 1 | [#27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27) Actual compact averaged block, full quartic and complete coefficient extraction (`stage40-wilson`) | wilson_majorana · [C12](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#c12) | Research / 需背景 |
| 2 | [#18](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/18) Magnetic vacuum normalization and the half-charge gluino bilinear (`A09-corners-magnetic-box`) | native_corners · [A09](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#a09) | Research / 需背景 |
| 2 | [#20](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/20) Positive-mass bounds on a single chiral insertion (`A09-corners-positive-mass`) | native_corners · [A09](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#a09) | Research / 需背景 |
| 2 | [#15](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15) B08：interacting mass-renormalization condition (`B08-wilson`) | wilson_majorana · [B08](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#b08) | Research / 需背景 |
| 2 | [#13](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/13) C12：局域 complement normalization identity (`C12-wilson`) | wilson_majorana · [C12](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#c12) | Research / 需背景 |
| 2 | [#16](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/16) E07：完整 Wilson current-defect inventory (`E07-wilson`) | wilson_majorana · [E07](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e82670eaaf1b004d1687534df7379503668b00fb/n1/milestones/catalog.md#e07) | Research / 需背景 |

1. Read [CONTRIBUTING.md](CONTRIBUTING.md); reproduce the relevant pinned input.
2. Claim one issue; record the human operator, agent assistance, branch and full base SHA.
3. Deliver its bounded packet in a PR and obtain a separately attributed scope review.
4. Close the task only after its deliverable is accepted. Scientific credit follows the separate milestone workflow.

## Existing research PRs · 研究分支索引

These were open at the snapshot. 点击 PR 查看当前状态；stacked PR 的 base 分支需保留。

| PR | Snapshot purpose | Base branch | Pinned head |
|---|---|---|---|
| [#1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1) | Controlled classical/quantum error bounds; separate physical-measure matching remains open. | `main` | [`6eda9b504546`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/6eda9b504546c313b0f1a614fe41bccf51299ad6) |
| [#2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2) | Quartic native matching and separate formal joint BV construction. | `main` | [`8e7332351ab8`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8e7332351ab84375cbb64908822373ab64acbc9d) |
| [#3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3) | Auxiliary compact Hamiltonian model; not the four-dimensional target. | `codex/n1-quartic-joint-blocking-20261123` | [`48623d21e5ba`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/48623d21e5ba65944925ebcfcd615a55b025d303) |
| [#4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/4) | Native chiral selection and separate Wilson reflection positivity. | `main` | [`7dd2f9a1126e`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7dd2f9a1126e1532cb0ecde08b77e271f8076fa1) |
| [#5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/5) | Native determinant tails and Wilson positivity extensions. | `main` | [`dd40dd2cf163`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/dd40dd2cf16359a2d37e3fa16a2da7d1ccc0a7a8) |
| [#6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/6) | Wilson transfer positivity and native determinant locality. | `main` | [`11cdc3207dec`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/11cdc3207decc85fb4fb053057bf122dde6e9be2) |
| [#7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/7) | Physical source bounds; stacked on PR #6. | `codex/n1-transfer-locality-20261124` | [`dca73e7869c3`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/dca73e7869c364b5a1a712f1da1ce65a6974ef6a) |
| [#8](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/8) | Canonical frozen map and reviewed Wilson score 40. The pinned reconciled assessment includes C07, C13 and C12 with separate AI reviews, preserves native scores 25/26 and the concurrent PR65 packet, and leaves physical next-input closure and tuning open. This head is the observed canonical snapshot before integration; use the immutable milestone source for the accepted assessment. | `main` | [`8b2f2e4e158e`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8b2f2e4e158e95b70745e02cf91e2926d3805a96) |
| [#30](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/30) | Reviewed stage40 continuation stacked on PR #8: full compact scalar and complete quartic/extraction progress; no new completion points. | `codex/n1-milestone-map-20261124` | [`6b374823bc32`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/6b374823bc32135bf2dbeefeccc2b82db28bd0f1) |
| [#35](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/35) | Independently reviewed closing sequence 35 + 1 (C07) + 2 (C13) + 2 (C12) = 40; complete-source compact component, all 68 extraction channels and exact tagged histories. Every frozen criterion is unchanged; concurrent PR65 evidence is preserved without additional credit. | `codex/n1-milestone-map-20261124` | [`e82670eaaf1b`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e82670eaaf1b004d1687534df7379503668b00fb) |
| [#45](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/45) | Complete compact reference and strong compensator proofs, genuine real local support, analytic soft weights and conditional full operator extraction; exact 12,288-source and 171-monomial certificates. The pinned ledger accepts only prior C07 (+1), with zero new C12/C13 points. | `codex/n1-milestone-map-20261124` | [`2cbfa2bbdeca`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2cbfa2bbdecaea01ef5da55f34714aba60b4cd3c) |
| [#65](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/65) | Reviewed 25-file compact/source joining packet at 31e6cd68a5e8ae0ba497f2b16fdbbd0aa7e2e79b and evidence ledger at 99301b014bc0720e013e3c684dcb20f8cc19b687. All 225 statuses and every criterion are preserved; no new credit. This is the observed pre-coordination head. | `codex/n1-milestone-map-20261124` | [`99301b014bc0`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/99301b014bc0720e013e3c684dcb20f8cc19b687) |

## Maintain this layer · 日常维护

```sh
python -I -B coordination/manage.py render
python -I -B coordination/manage.py check
```

`check` checks metadata, pinned snapshot integrity, dependencies and this generated page. It does not validate analytic proofs or run the scientific calculations.
变更研究判据或评分时，先按 milestone workflow review 并发布证据；随后更新 source pin 和其原样 assessment 副本。
