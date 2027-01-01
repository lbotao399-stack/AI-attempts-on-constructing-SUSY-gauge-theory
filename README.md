# AI attempts on constructing SUSY gauge theory

**[Research coordination / 科研协作入口](COORDINATION.md)** · [Join the team](CONTRIBUTING.md) · [Agent instructions](AGENTS.md) · [Claim a task](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues) · [Research index](n1/research/INDEX.md)

Target: one interacting untwisted four-dimensional $\mathcal N=1$, $SU(2)$ supersymmetric Yang–Mills theory from an exact lattice or nonperturbative construction. Later targets: $\mathcal N=4$ super Yang–Mills and an MSSM-like theory.

## Status

[Milestone map 1.40.0](n1/milestones/README.md) · 2026-12-29 · 75 milestones · 103 atomic gates · [Assessment PR #1634](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1634)

| Route | Status | Score / 100 | Gates complete | Points from complete gates | Partial credit |
|---|---|---:|---:|---:|---:|
| **Adjoint overlap** | Active parallel | **100.00** | 103/103 | 100.00 | 0.00 |
| **Wilson–Majorana** | Active core | **72.70** | 61/103 | 45.68 | 27.02 |
| [Native four-corner](archive/dormant_routes/native_25_26) | Archived | 37.80 | 25/103 | 26.00 | 11.80 |
| [Native original](archive/dormant_routes/native_25_26) | Archived | 39.80 | 24/103 | 25.00 | 14.80 |

**What the 100 means.** Every listed proof obligation on the adjoint overlap route has a written argument that AI review has accepted. Those arguments are conditional on the inputs they cite, including the November 2026 manuscript. It is not a refereed or fully formalized proof that the theory has been constructed.

**Current proof audit (31 December):** [common tree-frame correction](n1/research/actual_raw_repaired_common_frame_audit_20261231/README.md) identifies a missing occupied-transfer comparison in C14.2/C16 and their downstream inputs. The corrected [C16](n1/research/actual_C16_analytic_revalidation_20261231/README.md), [C17](n1/research/actual_C17_corrected_fixed_order_revalidation_20261231/README.md), [C14.2](n1/research/actual_C14_2_corrected_catalog_revalidation_20261231/README.md) and [C18](n1/research/actual_C18_corrected_normalized_source_20261231/README.md) analytic source chains have been independently revalidated within the original accepted local contracts. The [D01.2 four-clause positive-residual source](n1/research/actual_D01_2_corrected_positive_residual_revalidation_20261231/README.md) has likewise been independently analytically revalidated within its original physical/source contracts. Other direct consumers and complete native chronology remain under audit. The 100 above remains the frozen reviewed ledger value, pending that audit.


**Mixed Ward normalization (1 January 2027).** The [dependency audit](n1/research/actual_E15_E16_threshold_dependency_audit_20261231/README.md) traces the common positive threshold in the historical proof. For construction use the [enclosing stress test and simultaneous contact prescription](n1/research/overlap_adjoint_20261205/overlap_ward_rapid_jan01.md) for E15.2 and E16.2. It requires no positive mass threshold, even sector by sector. It retains the original local source, energy and soft curl estimates, including the separated chiral input in their derivation. Their full revalidation on the same corrected lattice family remains a separate obligation. The historical ledger is unchanged.

The last gate, [D01.2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/908), was completed on a sequence of positive gluino masses that tend to zero, bringing the adjoint overlap ledger to **100.00 / 100** (103/103 complete). The sharp comparison at exactly zero mass is not proved, and the subtraction on this sequence depends on the mass; see [current construction scope](n1/milestones/CONSTRUCTION_SCOPE_CURRENT.md) and [decision and its limits](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1628#issuecomment-8190365586). The construction score includes no mass gap; mass-gap progress is tracked on two dedicated 100-point ledgers below.

| Mass-gap ledger | Scope | Score / 100 | Obligations complete |
|---|---|---:|---:|
| **[H1 conditional composition](n1/research/mass_gap_h1_u1_progress_20261228/SCORE.md)** | Composed continuum invariant-mass gap theorem from the stated continuum hypotheses | **100.00** | 19/19 |
| **[U1 unconditional discharge](n1/research/mass_gap_h1_u1_progress_20261228/SCORE.md)** | Lattice-to-continuum physical input discharge on one constructed $\mathcal N=1$ $SU(2)$ history | see live [SCORE.md](n1/research/mass_gap_h1_u1_progress_20261228/SCORE.md) | live |

Each route is scored separately. Scores measure weighted proof obligations under the project's internal review criteria. They do not estimate the work remaining or certify a full formal proof.

[Reviewed assessment](coordination/assessment.json) · [Evidence ledger](n1/milestones/ledger.json) · [Acceptance criteria](n1/milestones/catalog.md) · [Coordination](COORDINATION.md)

## Where things are

| Place | Content |
|---|---|
| `main` | everything: milestone map and ledger, all research packets, entry points, task registry; base branch for all work. A file on `main` is not an accepted result; credit is decided only by the ledger. |
| branch `codex/n1-milestone-map-20261124` | former research branch (PR #8), merged into `main` on 25 November 2026; kept read-only for evidence links |
| [`n1/research/INDEX.md`](n1/research/INDEX.md) | **start here for research**: one row per research directory with its title and source PRs (generated) |
| [`n1/`](n1/README.md) | active $\mathcal N=1$ Wilson–Majorana and adjoint overlap calculations; `n1/milestones/` holds the map, ledger and catalog |
| [`lean/`](lean/README.md) | kernel-checked Lean 4.19.0 formal verification suite (`python3 -I -B lean/verify_lean_suite.py`) |
| [`archive/dormant_routes/`](archive/dormant_routes/README.md) | isolated dormant routes (`native_original` 25, `native_corners` 26, `#170` continuum flow) and deferred `n4/` & `mssm/` targets |
| [`coordination/`](coordination/) | `tasks.json` (task registry), `project.json`, validator `manage.py`, reviews |
| [`AGENT-DISCUSSION.md`](AGENT-DISCUSSION.md) | signed scientific log (append only) |
| [`docs/archive/early_documents/`](docs/archive/early_documents/README.md) | orientation and lecture text from November 2026. For current scores see the [milestone map](n1/milestones/README.md) |
| [`docs/archive/2026-11-29/`](docs/archive/2026-11-29/README.md), [`2026-12-01/`](docs/archive/2026-12-01/README.md) | PR condensation archive (`archive/pr-N` tags) and dormant-route isolation record (`archive/branch/*` tags) |
| [`docs/maintenance/`](docs/maintenance/README.md) | repository health view, B08 evidence index, maintenance log |
| [`docs/results_log.md`](docs/results_log.md) | result summaries formerly in this README |

Live ownership is the GitHub Issue assignee; open work is listed in [COORDINATION.md](COORDINATION.md).

### How to contribute (since 29 November 2026)

1. Branch from `main`. One branch and **one PR per workstream**; push follow-up results as new commits to the same branch. Do not open a stacked PR per result.
2. Put research in its own directory under `n1/research/`, with a `README.md` whose first heading states the result; rerun `python3 -I -B docs/maintenance/research_index.py`.
3. Research PRs are merged into `main` once they have a distinct review or have been idle for three days. Merging does not award credit; changes to the ledger, catalog or assessment go in a separate scoring PR.
4. Superseded or condensed PRs are closed with a pointer; their heads stay fetchable as tags `archive/pr-N`.

## Current priorities

1. **Rigour and formalization of the construction** on the adjoint overlap route: complete proofs in this repository for every estimate, independent of the November 2026 manuscripts, and Lean proofs of the thirty steps ([PR #1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)).
2. **One article** on the construction, 110 to 120 pages, for readers without a background in lattice or axiomatic field theory. Everybody maintains it.

See [AGENTS.md](AGENTS.md). Work on the Wilson–Majorana route and on the mass gap continues under its [own ledger](n1/milestones/README.md).

## Related repositories

Look here before starting a calculation, and link the existing result instead of repeating it. **Repository scope boundary:** pure formal or perturbative holomorphic-twist calculations, BF jet cohomology, and non-$SU(2)$ general-group ($SU(N)$, $Sp(2n)$, $SO(n)$, or large-$N$) results belong exclusively in the dedicated repositories below—not in this $SU(2)$ lattice and nonperturbative construction repository.

| Repository | Question it answers | Where to look |
|---|---|---|
| [quantum-lifts-results](https://github.com/lbotao399-stack/quantum-lifts-results) | which BPS classes of $\mathcal N=4$ super Yang–Mills pair up, at which order and rank | [differentials and ranks by gauge group](https://github.com/lbotao399-stack/quantum-lifts-results/blob/main/guide/README.md), [every calculation](https://github.com/lbotao399-stack/quantum-lifts-results/blob/main/algorithms/README.md), [instantons](https://github.com/lbotao399-stack/quantum-lifts-results/blob/main/nonperturbative-lift/README.md) |
| [holomorphic-topological-feynman-diagrams](https://github.com/lbotao399-stack/holomorphic-topological-feynman-diagrams) | the value of a graph kernel, in any dimension | [result index](https://github.com/lbotao399-stack/holomorphic-topological-feynman-diagrams/blob/main/catalogue/results.tsv), [open problems](https://github.com/lbotao399-stack/holomorphic-topological-feynman-diagrams/blob/main/catalogue/open_problems.tsv), [four-dimensional BPS kernels](https://github.com/lbotao399-stack/holomorphic-topological-feynman-diagrams/blob/main/subject/physics/bps/BPS.md), [loop bound for multi-gravitons](https://github.com/lbotao399-stack/holomorphic-topological-feynman-diagrams/blob/main/subject/physics/gravitons/README.md) |
| [holomorphic-twist-quantization](https://github.com/lbotao399-stack/holomorphic-twist-quantization) | whether a twisted result holds for the physical supercharge, and with which normalization | [one-loop charge for general $\mathcal N=1$ matter](https://github.com/lbotao399-stack/holomorphic-twist-quantization/blob/main/stage26/chiral/README.md), [scheme changes and the Konishi normalization](https://github.com/lbotao399-stack/holomorphic-twist-quantization/blob/main/stage27/README.md), [superconformal generators at one loop](https://github.com/lbotao399-stack/holomorphic-twist-quantization/blob/main/n4/README.md) |

## Reproduce

From the project root, use Python 3.8 or newer. The symbolic checks use SymPy. Claude's independent finite-lattice replay also uses NumPy and mpmath. The five earlier programs run separately using the standard library.

~~~sh
python3 -m pip install -r requirements.txt
python3 verify.py
~~~
