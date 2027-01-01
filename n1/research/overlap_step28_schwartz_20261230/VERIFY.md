# Reproduction, sources and trust boundary

Use this packet from the full repository. It resolves three groups of
sibling Lean sources by exact Git blob IDs. Neither the article checkout
nor the November donor has to be merged into the branch.

## Reproduction

Use Python 3.10 or later, Git, elan, Lean 4.32.0 and enough disk for the
donor project, Mathlib and the temporary oleans. From the root of this
repository, with an unused temporary directory, the following assembles
the same inputs without requiring a working Mathlib binary cache.

```sh
set -eu
packet="$PWD/n1/research/overlap_step28_schwartz_20261230"
root=$(mktemp -d)
article=7e958aa62187c293baa94044c5a5abf1d67488c0
donor=986dd35e0c0c930b90b0cd5886fb066ff7126be0
git fetch --no-tags origin refs/pull/1639/head
git worktree add --detach "$root/article" "$article"
git clone https://github.com/yang-mills-group/OpenAI-chiral-20261115 "$root/upstream"
git -C "$root/upstream" checkout --detach "$donor"
python3 -I -B "$root/article/formal/port.py" assemble "$root/upstream" "$root/project"
elan toolchain install leanprover/lean4:v4.32.0
python3 -I -B "$packet/verify.py" "$root/project" --jobs 2 --workers 2 \
  --receipt "$root/replay.json"
```

An existing project from the pinned article's `formal/setup.sh` works as
well. In this environment assembly and package checkout succeeded but the
binary cache returned HTTP 403. Mathlib was built locally. The last command
runs `lake build` for the actual Mathlib imports. Allow hours on a cold cache.
Use `--workers 1` for a lower peak memory requirement. The receipt path must
be new. No generated project, downloaded dependency or binary object belongs
in the research directory.

## What the verifier checks

* [Pins](upstream-sha256.json) cover all 99 upstream source files in the import
  closure and the three project configuration files. The article's
  `Paper.Target` blob is `967fa99dc901bf0d66349b641fde1156cf62364c`.
  The verifier checks the exact Lean revision and the nine package revisions
  in the manifest, including Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.
* [verify.py](verify.py) snapshots the source bytes and builds the complete
  local import graph under a new temporary root. The project's previous
  olean directory is removed from the search path. Lean's `--deps` must
  agree with the declared direct imports. Every module and the final audit
  compile with Lean 4.32's `--trust=0` command-line option. The audit
  prints the environment header's actual trust level and the verifier
  requires exactly one `TRUST 0` line. New and adapted analysis modules
  use `-DautoImplicit=false -DwarningAsError=true`. Existing upstream linter
  warnings are printed. A Lean panic is fatal even with exit code zero.
* [Audit.lean](Audit.lean) inspects **every** declaration in the local,
  analysis, `Paper` and `YM` modules. It excludes unsafe declarations and new
  axioms, and allows only `propext`, `Classical.choice` and `Quot.sound`
  in transitive axiom dependencies. The module list must coincide with the
  built graph. Counts include compiler-generated declarations.
* The audit separately walks the dependencies of selected input definitions,
  following bodies and structure constructor types, with theorem statements
  only. It rejects direct or transitive uses of the target and charge records
  along those paths. The strict scalar checks additionally exclude sector,
  Wightman, interaction and Ward records. The exact checked roots and
  exclusions are in the audit. This syntactic check does not certify that
  hypotheses are true, minimal or easy to prove.
* `leanchecker -v ChargeLimit D4Bridge SchwartzKernel FiniteTranslations Paper YM` replays the
  declarations of each listed module against its imports. The receipt requires
  equality of the entire replay list with the expected list, including
  multiplicities. This is a second use of the Lean kernel. Lean, its standard
  library, Mathlib and its pinned packages are trusted in this test. Scientific
  scope review and independent refereeing remain necessary.

## Cross-check with Lean4Lean

Use the same assembly commands through toolchain installation. To add a
second type checker to the full clean build, run the following commands
on a Unix host with a C compiler. The paths `root` and `packet` refer to
the variables in the reproduction instructions.

```sh
git clone --no-checkout https://github.com/digama0/lean4lean.git "$root/lean4lean"
python3 -I -B "$packet/checker/test_replay.py"
python3 -I -B "$packet/verify.py" "$root/project" --jobs 2 --workers 2 \
  --lean4lean "$root/lean4lean" --receipt "$root/cross-check.json"
```

The optional `--replay-threads` sets the thread count of Lean's own
`leanchecker`, defaulting to one. Both the ordinary and extended commands
require a complete kernel replay. The second checker uses one thread.
On machines with sufficient memory, `--replay-workers 3` splits the
same replay into three independent processes, each using the requested
thread count. This can save time on a large closure. Each process
rediscovers files for every requested module prefix, so there can be
a long pause before the first verbose line. The verifier checks the
exact object directory contents, the module list of each process
and the combined list with multiplicities. The default is one process.
Both source enumeration and object inventory are recursive. Each path
must round-trip through its Lean module name. In particular the files
under `ChargeLimit/Periodic/` participate in the same import, reachability,
axiom and replay checks as the top-level modules.

* The extended mode extracts selected Git objects for
  [Lean4Lean](https://github.com/digama0/lean4lean/tree/779c51fdea49c57c60f8039703605faae126b17f)
  and the project's Batteries revision `023ce7d62a0531e22a5331e20b587817a80d49ff`
  into an empty build directory. A SHA-256 digest covers each sequence of
  relative paths and file digests before building. The Lean4Lean sources
  are unchanged. Its upstream toolchain specifies 4.32.2. This build uses
  the project's 4.32.0 toolchain and a local Lake description with the
  pinned Batteries sources. The receipt records this configuration,
  the driver, the executable and the declarations checked.
* The [driver](checker/ReplayBundle.lean) adapts the
  [Ward replay](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/302c2f812075e1f0d94c76617b6085bc389e34b0/paper/ward/ReplayClosure.lean).
  It begins with Mathlib and its dependencies at trust level zero. It
  recursively reads the freshly built objects reachable from
  `ChargeLimit.Results` as data and submits declarations in dependency
  order to `Lean4Lean.Replay.replay`. It rejects project axioms, unsafe
  definitions and unrecognized conflicts. This provides a different
  implementation of type checking. It still shares Lean's compiler,
  runtime, object format, environment import code and the Mathlib base.
* Some Lean-generated theorems occur in several modules. The checker
  requires identical type expressions and universe parameters and
  checks **each** duplicate proof under a fresh name. A copied term
  cannot reference the original name. The audit also walks the constants
  referenced by each stored theorem type and proof to check axiom
  dependencies, including when another occurrence has the same name.
  The receipt's `copies` entries give the module, original theorem, whether
  the first declaration came from this closure, and whether proof terms
  compare equal.
* The only permitted omissions in this second checker are generated
  partial `_unsafe_rec` executables whose total companions are present in
  the same module. Every such name is listed. There is no theorem
  exemption. Numbers of additions can be smaller than numbers of
  declarations since a single inductive declaration generates several
  entries. The verifier compares **all** original module/name pairs and
  their classifications with the independent audit inventory. Both
  inventory digests are retained. The [negative tests](checker/test_replay.py)
  exercise losses, substitutions and false provenance. Timing messages
  can change the raw log digest without changing the inventory.

### A compiler failure retained for review

The initial unmodified build of [TargetTests](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e958aa62187c293baa94044c5a5abf1d67488c0/formal/overlay/Paper/TargetTests.lean)
exited successfully but logged 108 `Lean.Expr.appArg!` or `appFn!`
panic diagnostics in the sigma simplifications. That build was rejected.
The temporary copy expands the two affected tactic lines in `sigma_adjoint`
and `test_energy` by explicit Pauli entries. The original file and the
resulting copy are both hash checked. The target, definitions, theorem
statements and the other 98 article/donor sources are unchanged. The
[compatibility function](verify.py) shows every substitution. No edit to
the supplied project is required.

## Source credits

* The [vacuum deficit estimate](DISK.md) follows the question in the
  Step 30 selection note. The scale-dependent Poisson bound uses the
  circle-average method of the [November donor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Analysis/LogSlit.lean).
  The proof of the exponential moment and the simultaneous selection
  are local to this packet.

* [Article PR 1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7e958aa62187c293baa94044c5a5abf1d67488c0)
  for the definitions and regulator. Compare the later
  [Step 22 note](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/be3088e770458fa40ab17d97342285eb4f14c978/paper/notes/step22-low.tex)
  for the order of limits. See [PLAN](PLAN.md) for the November source
  comparison and the earlier overlapping-operator notes. The finite-cutoff
  proof uses the pinned article's `Paper.Step03`, `Paper.Bilinear`,
  `Paper.Index`, `Paper.Invariance`, `Paper.Step24` and their imports.
  See [the original one-site calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e958aa62187c293baa94044c5a5abf1d67488c0/formal/overlay/Paper/Bilinear.lean)
  and [Step 11](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e958aa62187c293baa94044c5a5abf1d67488c0/formal/overlay/Paper/Step11.lean).
  The multiple-site proof uses `Paper.gaussian_parts` and `Paper.six`
  directly. It does not import the single-site conclusion as a multi-site axiom.
* Renko6626 with Native Astra,
  [Step 17 finite translations](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/fd26954ee2b6e3424c842354ce74dcf548b4fb8f/n1/research/overlap_actual_source_20261231/translation).
  Five original source blobs, from `FiniteTargetTranslation` through
  `FiniteTargetCorrelation`, are pinned in the verifier. It places them
  under `FiniteTranslations` and changes only the four local import
  headers. All proof bodies and the `Step17Prep.Finite` namespace
  are unchanged. Their finite expectation theorem supplies the
  antiperiodic unit-translation signs in our diagonal calculation.
* Shaoyang Guo with GPT-6.3 Astra,
  [TestSeries](../mass_gap_h1_native_point_transfer_20261228/TestSeries.lean)
  and [TestComplete](../mass_gap_h1_native_point_transfer_20261228/TestComplete.lean),
  for the general Schwartz space analysis. The article toolchain needs
  the renamed import and updated summability signature in `TestSeries`.
* Claude Opus 5.6, [SchwartzKernel](../schwartz_kernel_20261230/README.md),
  for the compact-family argument, products and kernel theorem. The verifier
  ports eleven pinned modules to the article's Mathlib API. Compare also
  [Proportional](../schwartz_kernel_20261230/SchwartzKernel/Proportional.lean)
  for the convolution argument and [TailFamily](ChargeLimit/TailFamily.lean)
  for the extension to common decay estimates.
* Hope7Happiness with Claude Opus 5.6,
  [LatticeDag.Compact, lines 149–208](../lattice_gap_dag_20261229/LatticeDag/Compact.lean#L149-L208),
  blob `09063bb40888b8ad9161f1a2db65c4f4ce40d0cb`, for compact-ball jet
  separability. [Countable](ChargeLimit/Countable.lean) proves the version
  in the Schwartz topology needed here. [ChamberDense](ChargeLimit/ChamberDense.lean)
  uses the same idea on arbitrary compact subsets of strict time chambers.
* Renko6626 and the [Step 18 team](../overlap_step18_lean_20261230/README.md),
  [CutoffConvergence](../overlap_step18_lean_20261230/words/CutoffConvergence.lean),
  blob `492714f5c1d1d2b6b9bbaf79c264fefeef9274f4`, for the cutoff comparison
  used in [Tests](ChargeLimit/Tests.lean). The charge estimate requires a
  sublinear radius and losses of arbitrary polynomial order.
* Compare [TargetReconstruction](../target_reconstruction_20261230/README.md)
  for related spectrum and reconstruction work. No theorem from a separate
  reconstruction stack is used as an axiom.
