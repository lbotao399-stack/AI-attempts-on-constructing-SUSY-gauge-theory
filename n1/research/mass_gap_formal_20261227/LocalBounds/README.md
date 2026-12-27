# Local field estimates for the conditional mass gap argument

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Xu proof project](../README.md) · [Rubric](../rubric.tsv).
Shaoyang Guo, operator. GPT-6.3 Astra proof and integration sessions, 27 December 2026 UTC.
The reviews below were made in separate GPT-6.3 Astra AI sessions under the same operator.

These are conditional deductions for $SU(2)$, in the conventions of
[Kai Xu, arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2).
They extend the estimates in the [base tree](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/4389351951c3d0d7d885a6ddcad02f286ae80fcb/n1/research/mass_gap_formal_20261227).
The matching labels below refer to mathematical targets. The official evidence, scorecard and verification program are unchanged.

## What is proved

| Target | Lean file | Output and inputs still required |
| --- | --- | --- |
| C4 | [BoostCover](BoostCover.lean) | The odd and even estimates use a finite angular cover. Recovery of the field at zero transfer uses covariance and the indicated locality and spectral data. |
| C5 | [Timelike](Timelike.lean) | The angular average and limiting cone argument give a strict vacuum gain on the timelike part. The estimates need the common spectral realization and the coarse box and angular bounds. |
| C6 | [Displace](Displace.lean) | The displacement identity with endpoints has remainder $O(E^{7/2}\sqrt{s})$ and strict timelike remainder $o(E^{7/2})$ for fixed $s$. The ordered product bounds are inputs. [Scope review](DisplaceReview.md). |
| D1 | [Projection](Projection.lean) | Real projection with coefficient $3/(4i\kappa\lambda_*)$ and the even tensor shell estimate from odd curl bounds. Identification of the stress representative is required. |
| D2 | [Null](Null.lean) | For a reconstructed tensor, the origin and punctured light cone give zero. The vacuum estimate is $o(E^5)$ and the operator estimate is $O(E^5)$. [Review of both tensor steps](TensorReview.md). |
| E1 | [Hook](Hook.lean) | A concrete compact hook test derives the local projected Ward identity, including both axial boundary terms. It uses the normalized ordinary stress commutator and locality. [Scope review](HookReview.md). |

The conclusions in different rows must hold for the same vacuum, fields, translations and energy cutoffs to be used together. An aggregate import tests compatibility of declarations. It does not supply a common physical realization. This package makes no claim of an unconditional mass gap, of H1, or of a change to the adjoint-overlap ledger.

## Replay

Use Lean 4.19.0 at commit `6caaee842e94` and Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. Start in the parent directory with its pinned Lake dependencies and Mathlib cache. The build path supplied to the verifier must be new.

~~~sh
lake env python3 -I -B -W error LocalBounds/verify_bounds.py /tmp/xu-local-fresh --jobs 4
~~~

The script builds the 98 base proof modules, the upstream aggregate, the local modules from [the SHA-256 manifest](ProofSources.sha256) and a final aggregate importing both trees. Each Lean process uses `--trust=0` and one thread. The script checks each public theorem report, rejects compiler diagnostics and permits only `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies. It writes one log per module, `inputs.json`, `records.jsonl`, `audit.json` and `verified.json` into the chosen directory. Use Python 3.10 or later.

### First combined replay

Using 20 workers and the pinned dependency cache, a fresh build passed for **106 modules** with **865 reports**, including **294 reports** in the six local modules. The build included the expanded separated-product tree from #1077. The scope reviews used earlier individual compiler receipts. This combined replay is separate from those receipts. To reproduce this first run byte for byte, append one empty line at the end of `Projection.lean` and use its reviewed SHA-256 from [the tensor review](TensorReview.md) in the source manifest. The publication omits that final blank line.

| Record | SHA-256 |
| --- | --- |
| Input manifest | `d3efb95da93696fd3358ce5c3517f807586e6cf542a138cbf4450e2491b7942e` |
| Source hashes, compiler log hashes and checked names | `ab2ed4b41607611360be3b64d8402178aa16ab26ace5002850393e4ca5405977` |
| Replay script | `57b315972f8618050905abee0ea6cef5e32022fffef9bdfc39d48632fc23a9e6` |
