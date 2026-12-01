# Independent October RG inheritance audit

**Result:** the exact signed gauge push and scalar response machinery can be
reused under their stated hypotheses. The complete October induction has not
been transferred to the Wilson--Majorana theory. This packet supplies an
independent bounded Lean replay, exact symmetry calculations, two new bounded
analytic results, explicit failed-inference controls, and a normalization
correction. It requests no milestone or score change.

Task: [`october-rg-inheritance-audit`, Issue #110](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/110).
Human operator: Li Botao. AI system: ChatGPT, GPT-6 Astra Pro; author and
reviewer roles are recorded below. Date: 25 November 2026.
Route: Wilson--Majorana. Primary interface: C15; related C12--C17 obligations.

## What changes in the proposed inheritance

| Proposed use | Independently established result | What still has to be supplied |
|---|---|---|
| III.1 symmetric blocking reduces 68 channels | The 68-dimensional conservative complex tensor span has a 6-dimensional thermal invariant subspace; full hypercubic invariance would give 4. The selected upstream kernel covariance and integral identities compile. | The actual joint block, extraction and original-source dictionary must satisfy the symmetry. The existing ordered forest does not satisfy ordinary coordinate-permutation covariance. |
| III.9 coupling reset supplies the next coupling | Six scalar response/root lemmas compile in an explicitly adapted import environment. A new conditional negative-part bound controls the change of the reset root. | Actual positivity at both coarse calibration fields, the full `Income` bounds, `Remainder.shape`, `forced`, `recipe`, and the relevant fermion-mass condition on the same critical domain. |
| III.10 nonlinear step closes the induction | Source signatures identify the actual `Intake`, `Stamp`, Gaussian, support and summability obligations. | Complete Majorana/source estimates for the chosen joint block, every next-input parameter and radius, the tuned trajectory, and uniform iteration. The III.10 endpoints were not compiled in this run. |

The full source-contract analysis is in [source_contracts.md](source_contracts.md).
The existence of hypotheses in an intermediate pure-gauge theorem does not
show that the pure construction fails to supply them. This audit concerns
which hypotheses must be proved again after the theory and blocking map change.

## Concrete mathematical results

### 1. Symmetry, locality, and a local fermion block

The exact representation calculation gives:

| Sector | Conservative span | Thermal invariants | Full hypercubic invariants |
|---|---:|---:|---:|
| Vacuum | 1 | 1 | 1 |
| Majorana mass | 6 | 1 | 1 |
| First derivative | 40 | 2 | 1 |
| Curvature square | 21 | 2 | 1 |
| **Total** | **68** | **6** | **4** |

These are complex tensor dimensions, not a count of independent real physical
couplings. The thermal group keeps the antiperiodic time axis fixed. Equal
spatial periods are required for all spatial permutations. The existing
repository already records the thermal count and the forest obstruction;
our replay confirms them instead of claiming them as new.

The [symmetry proof](symmetry/symmetry_audit.md) constructs a centered local
fermion block from the 24 path orders on each disjoint 81-site cell. Its common
root coefficient is the original `1/9`, so the averaged block has Gram bounds

\[
 \frac1{81}I\le \overline Q\,\overline Q^\dagger\le I.
\]

Its polar correction is coisometric, local to one cell, gauge covariant and
compatible with the stated charge-conjugation and thermal transformations
on all compact configurations. The proof retains the original Majorana-kernel
normalization. Integrating retained fields without retained-source insertions
preserves every original-source coefficient. The retained-source dictionary
changes with the block. No old analytic RG estimate is asserted for this new
block without a new proof.

A separate exact example rules out a naive locality argument: averaging two
normalized product kernels with one common global sign produces connected
correlation `1/4` between sites at arbitrary separation. Thus averaging whole
kernels over global symmetry tags does not automatically preserve the
connected locality estimates needed by the induction.

### 2. Signed push and conditional reset stability

The positive gauge kernel acts on integrable signed Banach-valued source
coefficients and preserves their integral. PR #53 already formalizes the
associated norm contraction, and its exact source was compiled here.

The new [reset calculation](signed_reset_transfer.md) proves a sufficient
condition in the upstream response setting: if the negative fraction of the
pushed absolute body is bounded by `r < 1/2` at **both** calibration fields,
both signed values are positive and the logarithmic contrast changes by at
most `-log(1-2r)`. For the same template and two admitted roots the existing
positive response margin gives the corresponding root-displacement bound.
This does not establish that the physical Majorana output meets the condition
or that its full activity remainder has the required shape.

Exact finite controls show why these assumptions matter. A strictly positive
normalized two-point kernel pushes the signed input `(3,-1)` to
`(-1/2,5/2)`, while the total integral stays `1`. A positive integrated
partition therefore does not imply positivity at a fixed coarse field.
Two matching probes do not determine the entire output. Positive coarse
values do not bound the original-source norm, and a vanishing vacuum
Pfaffian does not remove its saturated source coefficient. These are
counterexamples to generic inferences, not counterexamples to the physical
Wilson theory.

### 3. An actionable normalization correction

The literal actions in the two pinned sources obey

\[
 \frac{S_W(U)}{g_a^2}
 =\frac{2}{g_a^2}\sum_p(2-\operatorname{tr}_{\mathbf2}U_p)
 =\frac{4}{g_a^2}\sum_p\left(1-\frac{\operatorname{ReTr}_{\mathbf2}U_p}{2}\right)
 =\frac{4}{g_a^2}E(U).
\]

The common Wilson coefficient is therefore `beta = 4/g_a^2`. PR #53's
initial `beta_lgt = beta/2` cannot be used as a conversion between these
same actions. Its later pure coefficient `11/(3*pi^2)` and massless
Majorana one-loop coefficient `3/pi^2` already use the correct common
convention. The [minimal patch](patches/README.md) is checked against the
exact PR #53 input; it does not alter the independently owned branch.

## What actually ran

| Check | Actual result | Boundary |
|---|---|---|
| Archive versus review submission | 9,508 files; zero missing and zero different; official integrity command passed | Source-byte integrity only |
| Fresh unchanged-source Lean build | 39 original project modules; 7 upstream declarations and 2 exact PR #53 declarations checked | Pinned Mathlib cache used; not a fresh build of all dependencies |
| Selected axiom reports | Only `propext`, `Classical.choice`, `Quot.sound` for all 9 selected declarations | No claim about every declaration of the complete submission |
| Scalar-root import adapter | 6 declarations passed with the same three axioms; original definitions and proof bodies unchanged | One explicit import substitution; not an unchanged build of all III.9 |
| Exact symmetry replay | All 96 thermal and 384 hypercubic group elements; exact projectors, Clifford checks, compact Gram identities, and global-tag control passed | Finite algebra plus the separately reviewed analytic proof |
| Prior forest replay | Full 972 fine and 12 coarse directions; 12 changed endpoint blocks; squared difference `429056/114075` | Existing finite counterexample replay |
| Signed/reset controls | 1,377 rational push cases; 1,089 nonlinear response pairs; 11 product laws; 17 Pfaffian masses passed | Finite controls do not prove an actual Wilson output estimate |

See [replay/README.md](replay/README.md) for complete commands, receipts,
compiler and dependency pins, source hashes, failed cache attempts and exact
scope. The run did **not** compile all 43 acceptance-review modules, replay
the Comparator endpoints/negative controls, or certify the full October
construction. III.9's large physical supplier modules and III.10 retain
source-review status. Historical PR #53 results are not counted as this run.

## Immutable inputs and prior work

| Input | Revision |
|---|---|
| Canonical PR #8 research input | `82be13a88f2fc0b8f30fa39f2201da0fc538b63f` |
| PR #53 Majorana/October packet | `124467b82fc5ba98dd409255d531951a3e848a69` |
| Issue #85 recovery packet | `20c520299e98e1c669942e54bbc4b8cd8f663b15` |
| October archive | `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464` |
| Review-package source | `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8` |

[PR #53](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/53)
already supplies signed-kernel formalization, pure-running analysis and
reproduction work. [Issue #85](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/85)
contains the parallel October recovery by Claude Code and its labelled
agents, including the `Income`/`Remainder` distinction. This task preserves
both scopes. Its independent additions are the actual bounded replay, the
new local polar block and quantitative bounds, the global-tag obstruction,
the conditional signed reset estimate, and the normalization correction.

## Acceptance and continuation

The canonical Wilson score stays **40/100**. C12 and C13 remain complete
at their already accepted component/first-output scopes. C14 remains
partial; C15, C16 and C17 remain open. The complete unchanged C15 acceptance
and the exact first missing estimate are in [work_packet.md](work_packet.md).
No ledger, assessment, existing criterion or prior proof file is edited.

The next physical task is to choose and fix the **actual joint block**, then
prove its complete source and output bounds on the same admitted critical
domain. For an October-style scalar reset this includes the two-point
positivity and full `Remainder` suppliers. A scalar root, a smaller invariant
tensor space, or a coisometric auxiliary fermion block alone does not supply
these estimates.

## Reproduce and inspect

The finite scripts use only the Python standard library. From this directory:

```sh
python3 -I -B verify_signed_reset.py --output /tmp/october-signed-reset.json
python3 -I -B symmetry/verify_symmetry.py --output /tmp/october-symmetry.json
python3 -I -B verify_packet.py
```

The first two outputs must match the committed certificates byte-for-byte.
The last command checks packet hashes, compiler receipts and exact stated
scopes; it does not execute Lean or prove the analytic statements. See
[replay/README.md](replay/README.md) to repeat the compiler checks.

| Work | Author/executor | Distinct internal AI review |
|---|---|---|
| Source contracts and normalization finding | `upstream_audit` | Root integration/source review |
| Symmetry proof and exact verifier | `symmetry_audit` | [`lean_replay`](replay/symmetry_scope_review.md) |
| Signed reset proof and exact verifier | Root | [`upstream_audit`](review/root_signed_reset_review.md) |
| Lean replay and receipts | `lean_replay` | Root receipt/source-hash review |

All agents are ChatGPT, GPT-6 Astra Pro, under Li Botao. The separate
mathematical reviews are internal AI review, not external human refereeing.
Only the explicitly recorded compiler checks are Lean verification.
