# October pure Yang–Mills: reproduction and understanding first

**Current objective:** completely reproduce and understand the 28 October 2026
pure Yang–Mills construction before starting new supersymmetric extensions or
score-target work. This is Li Botao's direction of 25 November 2026.

Task: [#112, `october-pure-reproduction`][task]. Branch:
`work/october-pure-reproduction-20261125`. Project input:
`682f6360f0271a86f725d44f710d76970e974520` on `main`.
The accumulating implementation and review are in [PR #113][pr].
Human operator: Li Botao. AI system: ChatGPT, GPT-6 Astra Pro, with separately
attributed source, mathematical-reading, replay and review roles.

## Reproduction status

**Complete independent reproduction has not yet been established.**
The official source-integrity stage has passed on a separate local copy.
The pinned Lean 4.32.0 toolchain and dependencies have been installed, the
dependency cache has completed, and the official full source build is running.
At 12:57:51 UTC on 25 November, 2,194 project modules had compiled freshly,
including 2,188 `YM` modules, without a source-build error. The log contained
45 warning lines, including the expected reference-challenge `sorry` and
original linter warnings. This is progress evidence, not successful completion
of the build. Both supplementary audit queues were still waiting and had
issued no Lean commands.
Live and final compiler evidence is retained under [replay/](replay/).
The official runner's `result.json` is authoritative for its own run;
`running`, `failed`, and interrupted runs are not successful verification.

| Acceptance gate | This run's status at the third mathematical checkpoint |
|---|---|
| Original submitted bytes | Passed: 9,508 files |
| Review source and OS correspondence | Passed: 43 review files; four exact correspondence declarations |
| Pinned toolchain and dependency installation | Lean 4.32.0 and nine dependency revisions checked |
| Complete original submission build | Running; not yet passed |
| Fresh 43-module review and 13 required axiom reports | Pending the original build |
| Pinned Comparator/exporter and all four controls | Pending |
| Original, combined-acceptance and OPE Comparator endpoints | Pending |
| Closing integrity check and official `all` success | Pending |

Historical source receipts and PR #53/#111's bounded checks are useful inputs.
They are not added to this run's completed-gate count. The original 17-headline
audits and seven explanatory examples also have separate status from the
current official `all` runner; see the [acceptance audit](source_identity_and_acceptance.md).

## What has been reconstructed mathematically

1. [Finite law, coupling conventions and the exact limiting statement](foundational_derivations.md):
   the compact Wilson integral and its denominator; all factors in the action;
   the actual uniform running statement; renormalized local insertions;
   full ultraviolet convergence followed by infrared subsequence extraction;
   the selected centered stress-trace coefficient.
2. [Exact blocking derivation](exact_blocking_derivation.md): all site and bond
   tag sums, Haar-noise normalization, the complete positive kernel, the
   justified interchange of integrals and preservation of the original
   vacuum denominator at every depth.
3. [Actual pure-gauge supplier chain](understanding/pure_supplier_chain.md):
   the full activity class; `Intake` and `Stamp`; actual physical `Income`
   and `Remainder`; same-history shooting; the Cauchy argument; the mixed
   hierarchy, phase construction and reconstruction. The outstanding deep
   proof-reading obligations are listed explicitly.
4. [Source identity, public meaning and acceptance gates](source_identity_and_acceptance.md):
   exact revisions, the same-witness requirements, scalar OS scope, separate
   OPE witness, all official pass conditions and historical evidence.
5. [Stationary quadratic energy](understanding/stationary_energy_derivation.md):
   the complete color-valued field, rooted correction and penalty term give
   exactly the coarse quadratic action. The linear response is identified
   by all three inner-product identities, including its norm, without
   discarding field directions.
6. [Physical coupling reset](understanding/coupling_reset_derivation.md):
   the regular and forced activities enter the same residual. The paid
   estimates give the strict lower slope, a unique interval root and its
   continuity. The output retains the same full density and recipe.
7. [Calibrated history and uniform running](understanding/history_selection_and_running.md):
   the exact lower and upper crossing margins are `-1/8` and `1/4` of the
   leading block logarithm. Nested intervals preserve all previous step
   certificates. The accumulated error divided by logarithmic scale
   vanishes uniformly in the cutoff and physical period.
8. [Connected-source propagation](understanding/connected_source_propagation_derivation.md):
   the finite nonrepeating rooted-family recursion gives `exp(γ)-1` from
   the actual weighted activity budget. The source prefactor and both
   halves of the cover-exponent reserve are retained. The repeating
   Mayer-log series has a different proof obligation.
9. [Full ultraviolet Cauchy argument](understanding/uv_cauchy_derivation.md):
   fix the physical data and coarse level before choosing the intermediate
   level and then the ultraviolet cutoff. The complete source tail,
   vacuum normalization, complex derivative estimates and quotient
   comparison give the Cauchy bound; extension from ancestral points is
   a subsequent step on the same full ultraviolet sequence.
10. [Scalar Osterwalder–Schrader derivation](understanding/scalar_os_derivation.md):
    the actual diagonal-flat test domain, all-arity factorial bound,
    reflection-positive finite sums, compact-cutoff estimate and
    cluster domination are derived with their complete hypotheses.
    The four-dimensional center-weight integral is exactly `16`.
11. [Complete one-loop coefficient](understanding/one_loop_coefficient_derivation.md):
    the full determinant variation, vector and ghost factors, raw second
    derivative, invariant color form, angular moments, radial measure and
    Fourier normalization give `-11*G.casimir/(24π²)` for the coefficient
    of the kinetic `log L` term. The three momentum regions retain the
    full error `A + A/(32π²) + 3D/(16π²)`.
12. [One-loop physical supplier and history passage](understanding/one_loop_supplier_provenance.md):
    the complete Ward and symmetry argument identifies the kinetic jet;
    finite-volume Hessian matching, the paid fluctuation bound and actual
    history constructors retain the same coefficient. Fixed strip and
    budget choices precede the block and later shell parameters.
13. [Uniform matrix remainder](understanding/one_loop_uniform_remainder_derivation.md):
    complete inverse derivatives, the full vector coercivity identity,
    all four bubble factors and both tadpoles give the error
    `D/flay(k)^3 + D*μ²/flay(k)^6`. The family proof supplies common
    constants before choosing `μ = 1/L.val`. The universal metric and
    upstream physical Taylor matching remain identified inputs.
14. [Joint large-field and packet producer](understanding/large_field_packet_producer_derivation.md):
    the common energy grant, correlated Gaussian estimate with shared
    warning witnesses, chart normalization, all six inherited logarithmic
    channels, determinant chains and local factors give the complete
    fixed-sector integral bound. Every factor reads the same Haar and
    Gaussian variables; no independent-warning factorization is assumed.
15. [Ordered infrared extraction](understanding/ordered_ir_extraction_derivation.md):
    the two compactness steps, exact cell measure, distinct dominating
    functions and reflection-positive limit retain one common table.
    Full ultraviolet convergence identifies the old fixed-period limits
    on the full mesh. The outer period sequence stays selected. The
    phase-average identity is derived under its actual representation
    and homogeneity hypotheses.

The source-level point recovered beyond the prior conditional-reset audit is
`VerifiedReset.Use.Machine.packet`: it supplies both `Income` and `Remainder`
from the same actual output construction. `Return.physical_shape` supplies
the full evaluator identity, and `Return.remainders` retains its recipe
witness. `Factor.worksNow`, the exact moves, and history selection then
retain these properties. This is a traced proof interface; the deep analytic
providers have separately recorded detailed readings below; the remaining
frontier and complete replay still have to be closed.

The eleven source registries under [understanding/](understanding/) record exact
file hashes and declaration tokens, distinguish definitions from proof-body
readings, and identify imported estimates. Their checker authenticates local
file identity and token locations only. It does not prove a supplier edge,
run Lean, or certify the mathematical reading. Registries overlap and their
counts must not be added as if they were disjoint.

## Exact source pins

| Material | Revision |
|---|---|
| Review package | `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8` |
| Original October source | `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464` |
| Existing broad reproduction, PR #53 | `0cc8a040cff477151e94472f83aa8835f324fcc0` |
| Existing Claude recovery, Issue #85 | `20c520299e98e1c669942e54bbc4b8cd8f663b15` |
| Existing independent inheritance audit, PR #111 | `0d6283ea26755b4393ee75194c68b03fc33a6427` |

The target is OpenAI's **28 October** submission. Craig's chiral-fermion
measure paper and the earlier Alpöge–Sussman–Claude draft are different
sources. The original source is preserved unmodified in the review package.

## How to replay the official construction

From `submissions/openai-20261028/` of the pinned committee repository:

```sh
python3 scripts/verify.py integrity
python3 scripts/verify.py all
```

Use the pinned Lean, Mathlib, Comparator and exporter versions. Do not upgrade
dependencies. The full run must pass its own build, fresh review, axiom audit,
control, endpoint and closing-integrity requirements. The source's documented
development Comparator launcher does not provide Linux/Landrun isolation.
Our replay record lists local setup, resource adjustments and actual failures.

## Completion and next work

The first prerequisite is the **complete unchanged-source replay**, including
all three substantive Comparator endpoints. In parallel, continue from the
reading frontier recorded separately in each derivation: the universal
all-period metric lower bound and upstream physical Taylor matching,
nonlinear local fluctuation and annulus estimates, repeating Mayer-log
summation, and the actual character representation and reconstruction
internals. The one-loop coefficient and uniform remainder, complete
large-field invoice, and ordered infrared limit now have their own bounded
derivations and reviews. Each completed reading unit must give its exact
hypotheses, formula, estimate, supplier and source. The checkpoint manifest
binds the reviewed note hashes; it does not convert the remaining imported
estimates into completed derivations.

Source pointers and successful compiler checks do not by themselves constitute
an independent human-readable derivation of every analytic estimate. These
two parts of the task have separate acceptance records. Existing supersymmetric
milestones and scores are unchanged. No new mass-gap or uniqueness claim is made.

## Attribution and review

| Contribution | Author/executor | Separate internal AI review |
|---|---|---|
| Source and acceptance audit | `identify_october_source` | Root source/integration review |
| Pure supplier chain and source registry | `ym_proof_understanding` | `identify_october_source` |
| Foundational and exact-blocking derivations | Root | `identify_october_source` |
| Stationary quadratic energy | `identify_october_source` | `ym_proof_understanding` |
| Coupling reset, calibrated history and scalar OS bridge | Root | `identify_october_source` |
| Ultraviolet Cauchy and connected-source propagation | `ym_proof_understanding` | `identify_october_source` |
| Complete one-loop coefficient | Root | `ym_proof_understanding` |
| Physical one-loop supplier and uniform matrix remainder | `ym_proof_understanding` | Root |
| Joint large-field and packet producer | `identify_october_source` | `ym_proof_understanding` |
| Ordered infrared extraction | Root | `identify_october_source` |
| Actual compiler replay and receipts | `pure_ym_replay` | Root receipt/source audit |
| Current priority and repository integration | Root | Separate packet review |

Review files are in [review/](review/). These are distinct internal AI reviews,
not external human refereeing. Only the specifically recorded compiler
executions are formal checks. All earlier work retains its authorship and
task ownership.
The stationary review is [stored beside its derivation](understanding/stationary_energy_source_review.md).

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[pr]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/113

## Focused continuation: quantitative renormalization group closure

The [closure packet](rg_closure/README.md) reconstructs the complete repeated-address logarithm and forced-multiplicity estimate, together with the joint Gaussian bound for overlapping large-field warnings. It retains the exact source constants, both support-exponent reserves, the actual physical supplier conditions and the prescribed next-scale family. Its independent integer/rational replay checks 33,024 logarithmic coefficients, 126,126 parent maps, and the warning-witness counts, with separate AI reviews and complete finite tables.

The packet also records fresh before/after official source-integrity checks and a dated inspection of the existing full compiler run. The full official replay remains a separate unfinished gate. This continuation adds no supersymmetric theorem or score change and preserves the original source and prior reproduction work.
