# From the smooth lattice correlation to a marked block integral

[Task 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · adjoint overlap · [article branch 1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639) · input `5b1b91cc40d588b172ca28741d5a700bbab3919b`. Li Botao operated OpenAI Codex GPT-6 for the derivation, implementation and author checks. Independent review is open.

## Where the comparison is exact

Start with [marked_correlation](Cutoff/Region.lean). At fixed lattice spacing, subtract the normalized integral of the native mark from `latticeCorrelation`. The result is the signed sum over fine faces of `increment` minus `actionIncrement`, each evaluated on the preceding faces in the prescribed order. The two terms change the cutoff and the action respectively. The theorem requires the displayed almost-everywhere identity for `denZ` at the finest scale. It keeps the echo average, the Wilson startup residual, the field matrix, the smearing weight and the order of fermion products. It gives integrability and a positive partition function.

* [Fiber](Cutoff/Fiber.lean) integrates the fermions first. [Seams](Cutoff/Seams.lean) transports the four antiperiodic cuts. [Oriented](Cutoff/Oriented.lean) determines the phase by the ordered filled frames. [Flow](Cutoff/Flow.lean), [Integral](Cutoff/Integral.lean) and [Startup](Cutoff/Startup.lean) transport product Haar to `city` and identify the bare integral. The bound $0<t\le 1/480$ puts the fermion links in the regular region via $8t\le 1/60$.
* [Transition](Cutoff/Transition.lean) proves `all_sources` for every Grassmann element, including singular overlap and unequal ranks. [Charge](Cutoff/Charge.lean) and [Ordered](Cutoff/Ordered.lean) apply it to the ordered correlation. There is no division by a pointwise Pfaffian.
* [Wick](Cutoff/Wick.lean), [Contacts](Cutoff/Contacts.lean) and [Native](Cutoff/Native.lean) prove the two inverse source changes using right derivatives. The raw reference pair is $+(\mathrm{onSpin}\,\mathrm{chargeConj})_{ij}$ in the given order of components $i,j$. [Separated](Cutoff/Separated.lean) cancels the $+6$ contraction against the prescribed $-6$ in either bilinear. A single strength field is unchanged. Cross contractions vanish at distinct sites.
* For a time-ordered Schwartz test, only injective site tuples contribute. With a parity-preserving field matrix and a set containing the indicated modes, [root_conditions](Cutoff/Region.lean) gives the envelope, gauge locality and `Reed.Fine` for the actual smeared mark. [FieldNorm](Cutoff/FieldNorm.lean), [Pairs](Cutoff/Pairs.lean) and [Physical](Cutoff/Physical.lean) give the finite product bounds. Each bilinear has operator norm exactly $4$.

## What must still be estimated

[flow_schedule](Cutoff/Exclusion.lean) proves that the smooth expectation of the hard event tends to zero on the indicated flow schedule. In [action_at_depth](Cutoff/Pressure.lean), for the action change on that event, the logarithm of the partition ratio divided by the fourth power of the side tends to zero. The ratio itself diverges when `A.direct < 1` and eventually equals one when `A.direct = 1`.

Given convergence of the tilted mean, [combined_iff](Cutoff/Comparison.lean) characterizes agreement with the target limit by vanishing of the signed sum above. [Sparse](Cutoff/Sparse.lean) treats changes on restricted sets under explicit size and source bounds. The full centered sum, marked evolution on the selected history and the physical limiting estimates remain open. No step or end-to-end credit is assigned by this supplement.

## Reproduction

Run from the repository root with a fresh work directory. The checker uses the pinned Lean4Lean source with the Lean 4.32.0 package configuration of the [Ward build](../ward/build_checker.sh).

```sh
W=$(mktemp -d)
sh formal/setup.sh "$W"
export ELAN_HOME="$W/elan" PATH="$W/elan/bin:$PATH"
bash paper/ward/build_checker.sh "$W/checker" "$W/project/.lake/packages/batteries"
bash paper/cutoff/build_checker.sh "$W/checker"
python3 -I -B -W error -u paper/cutoff/verify.py "$W" \
  --closure "$W/checker/build/.lake/build/bin/cutoffReplay" --report "$W/fresh.json"
python3 -I -B -W error paper/cutoff/verify.py --sources-only
```

The last command only compares local sources and selected coverage fields against [verified.json](verified.json). A new check requires the preceding build and replay. [verify.py](verify.py) reconstructs the port, checks the dependency revisions, uses plain Lake for parent modules, then compiles each supplement in a fresh directory with `--trust=0`, `autoImplicit=false` and warnings as errors.

## Author checks on 2 January 2027

Lean 4.32.0 compiled 30 modules and reported the axioms of 604 named proofs. Their union is `propext`, `Classical.choice` and `Quot.sound`. Starting from Mathlib and its dependencies, Lean4Lean replayed 56,155 declaration additions in 1,943 modules. These include 929 additions from the 30 modules here. The driver excluded 108 executable recursion helpers with checked total companions in their respective modules. No exclusion came from a cutoff module.

The first comparison of repeated theorem names failed on `YM.Boundary.Small.trainB.eq_def`. Two proofs can use different private splitters. The [driver change](closure.patch) requires identical universe parameters, theorem name lists and types, then submits the new proof under a fresh name. The run checked 282 such copies. Three generated names also occur in the base. For those names the proof must match the base proof exactly before replay. The driver rejected a project axiom and two incompatible propositions sharing a name in separate test runs.

The [pinned checker](../ward/build_checker.sh) uses Lean4Lean commit `779c51fdea49c57c60f8039703605faae126b17f` with the project compiler. This check covers the imported project closure above Mathlib. It does not certify the unused port, the unstated analytic estimates or the target theorem.
