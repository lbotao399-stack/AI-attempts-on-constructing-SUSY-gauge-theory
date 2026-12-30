# Reproduction, attribution and handoff

Task `overlap-formal-center-sector-20261230`, route `adjoint_overlap`,
existing D11/A09, [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655),
independent of the owner of [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639).
Human operator Renko6626. OpenAI Codex, GPT-6 family, 30 December
2026 UTC. The delegated request specified GPT-6.3-Astra. A finer
deployment identifier is not independently exposed. Internal reviewers
used the inherited model. This is a technical AI review with no
external refereeing, status or score decision.

The missing supplier addressed here is H2 of positive_words/moments
on the physical source dictionary. The next analytic verification
is the individual unmarked assumptions in README item 2 together
with the unmarked winding comparison and common prescriptions.
The analytic notes are conditional. No test infers uniform scale
constants from a finite run.

## Isolation and replay

Local branch `issue1655/marked-multiscale`, parent
`2132234d97c878a75827fbc268fe8642d228f42d`, tree
`967f700802ecee881992ac170871f40dbf43e6eb`. The only changes are
inside `n1/research/overlap_formal_center_sector_20261230/marked_multiscale/`.
The delivery archive's revision.json gives the resulting commit,
full and lane trees, every delivered Git blob and incremental
bundle SHA-256 without a self-reference in the tree. No earlier
lane, donor, shared formal or paper file is part of the change.
The historical input map includes #907, the #914/#936 history and
the actual pinned main paths. The November manuscript is a source
pin only.

Run from this directory using a standalone Linux Lean 4.19.0
distribution and Python with SymPy 1.14.0. The pinned executable
commit is `6caaee842e9495688c1567e78c0e68dbb96942aa`. Only Std
is imported besides the local modules. No Lake dependency is
resolved by this packet. Source comparison pins the donor's separate
Lean 4.32.0 and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`
in its manifest. It does not build or import that project.

```sh
export PATH=/tmp/lean-4.19.0-linux/bin:$PATH
python3 -I -B replay.py
python3 -I -B replay.py --sources /workspace/marked /tmp/flatdon /tmp/pfsource.zip /tmp/lowsource.zip /tmp/possource.zip /tmp/w4-november.pdf
```

The first command after PATH is the self-contained proof and fixture
replay. The optional second command produced [the log](replay419.log).
Substitute local paths in that order for the main Git object store
(including historical commits and #1639), donor checkout, P, low_list,
positive_words archives, and manuscript. [pins.json](pins.json)
records the exact bytes expected for the three archives and PDF.
For example the third ZIP SHA-256 is
`74720a65636943794e659729cb96667a15aae68074bc334a7b7cec8d95ab3f26`.
The verifier works offline. It checks SHA-256, Git object IDs,
trees, prescribed blob bytes, bundle prerequisites in an isolated
bare repository, #907's original input map, and the donor dependency
pin. For manuscript inspection I used `pdftotext -layout` on the
pinned PDF, in particular pages 84–191 covering §§7–13.

**Compatibility note for the earlier low_rank_pressure replay.**
The coordinating replay of `757712ea760e6d794c32193f434b6d025916c9f9`
reported a scratch Git reachability caveat in optional `--sources`
when using shallow objects. Its pins were independently verified.
Exposing objects by an alternate does not by itself make a bundle's
prerequisite reachable from a scratch ref, or define the corresponding
shallow boundary. The new verifier creates a local base ref and records
the exact base as a shallow boundary in its private scratch repository.
It still verifies every pin. No prior code was changed. I checked the
new verifier against a second bare repository made by fetching just
the six original required commits with `--no-tags --depth=1` from
the local checkout, with no branch heads. The complete logs agreed
byte for byte.

## What the replay checks

The Lean commands use a fresh private directory for object output
and LEAN_PATH. The audit checks the names and exact output of every
public theorem. The 28 reports in [axioms419.txt](axioms419.txt)
use only subsets of `propext`, `Classical.choice`, `Quot.sound`.
No placeholder, new axiom, unsafe or native decision proof is used.
The exact fixture commands below also run inside replay.

```sh
export LEAN_PATH=$(mktemp -d)
lean -DwarningAsError=true -o "$LEAN_PATH/Slots.olean" Slots.lean
lean -DwarningAsError=true -o "$LEAN_PATH/Marked.olean" Marked.lean
lean -DwarningAsError=true Audit.lean
python3 -I -B -W error check_stencil.py
python3 -I -B -W error check_held.py
python3 -I -B -W error check_budget.py
```

* [Slots.lean](Slots.lean) covers changing lifts and the four AP
  character, reconstructing matchings from the signed physical keys,
  product-of-row-sums majorization, and the failure on deleting the
  list identifier. For a client, index one surviving raw, incoming
  and reduced comparison product by a common finite ordered list.
  Prove distinct physical keys within each pool after reduction,
  retain the order for contraction signs separately, and apply
  `MarkedMultiscale.Slots.physical_code_injective` and
  `matching_majorant` to valid involutions. Include list, sign,
  spin and color in the target key, with paths charged in the row
  weights. A Wick formula or analytic row bound is a separate input.
* [Marked.lean](Marked.lean) covers finite factorial compression,
  the charge filter, the scalar/active degree convolution with
  terminal gain, the linear-plus-quadratic surplus after clearing
  denominators, the separated-component obstruction and the
  residual-degree inequality. Invoke `terminal_gain` on finite lists
  after separating the scalar exponential (including its unit) from
  the active terms, and `residue_gain` on a single product at a time.
  The real-weight extensions used in the proof are explained at
  (M5) and (M6b). Neither module asserts analytic estimates for
  the source operator.
* [check_stencil.py](check_stencil.py) uses rational quaternion
  arithmetic at side 32. The 28 twists have two fixtures each, rank
  two and three. All independent cover links have chord below
  $1/4096$, hence all corrected faces have chord below $1/1024$.
  For $g_{\rm bare}=1$ in stencil units the quaternion coefficients
  are converted to the actual $T_i=-i\sigma_i/2$ basis.
  Each fixture checks 24 leaves and four shifts, 1,344 and 224 in
  total. A non-diagonal local gauge and the AP partner signs are
  checked. At full rank a positive symmetric inverse square root
  is verified by $H^2 YY^T=1$ and principal minors, with orthonormal
  polar rows. At rank loss the polar array vanishes. Leaving off
  the correction changes a column ratio in all 28 rank-three cases.
* [check_held.py](check_held.py) checks an exact marginal against a
  Schur complement, the singular duplication on another sheet, and
  the normalized density derivatives through six for an exactly
  integrable moving channel. For a discontinuous half-line test the
  score integrals match the independently differentiated Gaussian
  distribution. This channel exemplifies the holding operation.
* [check_budget.py](check_budget.py) checks 5,460 occupancies, 3,691
  neutral disjoint products, and 1,722 exact scale pairs. It includes
  the wrong result from premature compression of two copies, the
  relative chirality signs, two distant neutral groups, the scale
  reinflation identity and the geometric sum in (M9).
  [exact.json](exact.json) records the deterministic outputs.

## Separate internal checks

Codex root wrote the derivation, assembled the proof and replay,
and checked the source interfaces. The operator agent supplied
Slots.lean. The diagnostics agent supplied the stencil fixtures.
The final conversion to the $T_i$ basis is by root. Internal
read-only checks were assigned separately from each contribution.

* The locate agent checked the local gauge and short-term proof
  against A and the actual manuscript, including the fixed output
  halo, physical projection distances and interpolation paths. A
  final pass checked the explicit assumptions and replayed the
  stencil conversion in the physical color convention.
* The operator agent independently reviewed the joint marginal,
  comparison/seed accounting and incidence expansion. In particular
  the incoming product is now explicitly formed before off-domain
  extensions. This agent also checked the later (M6b) and (M9),
  replayed Marked.lean and audited its 14 public theorems.
* The diagnostics agent reviewed (M1)–(M8) against the source
  compensation, requested explicit tag independence, and suggested
  the shrinking surplus, residual-degree refinement and the slow
  window. The mathematical proof uses the resulting conditions
  explicitly. The final interval argument needs the uniform
  holomorphic and real inputs in (M9).

The checks leave the unmarked analytic transfer, any use on
unverified fixed auxiliary choices or exceptional targets, and the
seven resonant and 28 odd classes open.
