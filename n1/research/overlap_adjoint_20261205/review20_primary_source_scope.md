# Primary-source scope for the overlap continuation toward twenty

Human operator: Li Botao (李博滔). Reviewer and source-audit author:
ChatGPT GPT-6 Astra Pro `/root/overlap_review20`.
Date: 5 December 2026 (Asia/Shanghai).
Task: Issue #305, `adjoint_overlap`.
Input main: `cb21183508cb783bdaf09cd3ba66e7a25328bf19`.

This source audit carries **zero completion points**. It identifies which
external arguments can be used and which physical statements still require
new proofs. The separately reviewed eleven-point input remains the baseline.
Acceptance decisions on new authored proof files are recorded separately.

## 1. The overlap operator and the target measure are already fixed

The November donor is
[`yang-mills-group/OpenAI-chiral-20261115@986dd35e0c0c930b90b0cd5886fb066ff7126be0`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0).
The repository's prior
[complete-operator audit](../november_majorana_transfer_20261201/adjoint_full_operator_audit.md)
states the exact representation-independent kernel declarations and the
required adjoint and temporal-boundary extensions. In particular:

- `YM/CF/Operator/Gap.lean`, the generic Wilson-frame gap, supplies the
  defining Hermitian kernel gap on the stated admissible field set.
- `YM/CF/Operator/Series.lean` and `YM/CF/Lattice/Overlap.lean` supply the
  full overlap operator with its literal factor one half.
- `YM/CF/Matter/Mass.lean` uses the donor's SU(5) representation and center
  charges. Its gauge exclusion of a fermion mass does not apply to one
  adjoint SU(2) Majorana field, whose color bilinear is gauge invariant.

Those inputs have already been used in the eleven-point packet. Repeating
them does not establish an actual physical fine-block inverse, a positive
joint source representation, or an interacting massless trajectory. New
source maps must preserve the existing complete Majorana polynomial and its
unsquared normalization.

## 2. What the free overlap reflection-positivity theorem proves

Primary source: Y. Kikukawa and K. Usui, *Reflection positivity of free
overlap fermions*, Physical Review D **82** (2010) 114503,
[DOI](https://doi.org/10.1103/PhysRevD.82.114503),
[arXiv:1005.3751v3](https://arxiv.org/pdf/1005.3751v3).
The reviewer read the primary PDF, including Section VI, equations (60)–(63).

The theorem establishes link-reflection positivity for free overlap fields,
including Majorana fields, and the paper treats nongauge interactions such
as chiral Yukawa terms. Its free finite-volume prescription has periodic
space and antiperiodic time. Section VI explains the domain-wall route:
the free Pauli–Villars system preserves the required positivity, whereas
its interacting bosonic spinor action fails the stated reflection-invariance
identity because covariant temporal and spatial differences need not commute.
This obstructs that particular proof; it is not a theorem that interacting
overlap reflection positivity is impossible.

Consequently, importing only positivity of the five-dimensional Wilson
fermion numerator and discarding its Pauli–Villars denominator would change
the physical measure. Neither the domain-wall numerator nor the existing
nonnegative adjoint Pfaffian proves B02 for the present source-complete gauge
integral. A proposed domain-wall comparison must retain its determinant
ratio, all original source coefficients, and the normalized error bound.

## 3. Scope of the current OpenAI exposition

Primary source: Nathaniel Craig, OpenAI,
[A step toward defining the Standard Model on a lattice](https://openai.com/index/step-toward-defining-the-standard-model/),
read on 5 December 2026.

The exposition describes the finite-spacing gauge-invariant chiral measure
and its refinement-based phase construction. In its discussion of subsequent
work it explicitly leaves finite-spacing reflection positivity as a question.
Its separate mention of an interacting continuum construction does not
identify that finite-spacing question with the present adjoint Majorana
regulator, nor does it supply an automatic SU(5)-to-SU(2) transfer.

The pinned November mathematical source and its exact hypotheses, rather
than a broader exposition, must therefore be used for any claimed transfer.
The current work can adopt its complete-source comparison strategy while
proving the actual adjoint measure, averages, source norms and defects.

## 4. How the unchanged gates will be reviewed

The current map is 1.6.0. The following distinctions follow its actual
acceptance clauses and `milestones/workflow.md`, Section 4; they do not amend
those clauses or preapprove an unfinished proof.

| Gate | Actual obligation in this continuation | Conclusion that is still separate |
|---|---|---|
| B04 | A source-faithful temporal/reflected Euclidean form, full word insertion, graded adjoint and complete coincident contact rule, with its norm and any error stated | Positive Hamiltonian reconstruction and B02 positivity |
| B05 | Volume-independent bounds on the complete normalized reflected/time-word/contact functional in the actual B04 norm on a stated mass interval | A massless or ultraviolet-uniform source estimate |
| B06 | Actual local source/contact embeddings, common-box agreement of the inserted polynomials, and uniform approximation in the normalized source form | Equality of normalized expectations in different volumes |
| C05 | Ordered-product Haar disintegration and a normalized physical Majorana blocking kernel, with exact dilation and every fine source retained | A useful fine-block inverse or analytic output bound |
| C06 | Coefficientwise repeated physical blocking, all accumulated contacts and exact transport of the actual regulated axial or breaking law | All-domain anomaly cancellation or uniform multiscale induction |
| C10 | A joint density norm and explicit product, contraction, conditional-integration and physical-rescaling estimates for that actual blocking map | Uniform normalized correlations or a critical trajectory |
| E02/E04/E06 | The actual complete finite-regulator current, source-derivative and untwisted Ward identities, including all signs, original gauge/collar terms and zero modes | Vanishing supersymmetry defects in a physical limit |

The physical source/reflection defect must be recorded separately wherever
the source-form implementation requires it. A bounded but nonvanishing
defect is not the B02 asymptotic positivity theorem. A normal-ordering chart
must be explicitly reversible to every original raw source minor; its
reference contact covariance must not be called the dynamical equal-time
covariance or the operator-valued Ward contact theorem.

For E04, an exact same-resolution normalized covariant Gaussian source lift
may be a legitimate calculation of the actual two-source functional. The
acceptance does not require a dimension-reducing block. Such a lift must
retain the full scalar Gaussian factor, derivatives of the actual average,
the possibly singular physical Schur matrix, every zero/two/four-position
minor, and the actual supported Haar derivative. It cannot be relabeled as
the absent C01 physical fine-block estimate.

## 5. Publication boundary

No B02, A09, continuum or supersymmetry-restoration completion is inferred
from this audit. No score is changed here. Distinct analytic reviews of new
proofs, including any failed intermediate claims, must precede a separate
scoring update. The existing full-field content, overlap normalization,
admissible gauge weight and thermal boundary prescription remain fixed.
