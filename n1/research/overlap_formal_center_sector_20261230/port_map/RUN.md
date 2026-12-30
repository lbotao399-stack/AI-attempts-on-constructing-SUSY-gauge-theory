# Reproduction and scope receipt

**Task.** [overlap-formal-center-sector-20261230, #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655), `adjoint_overlap`, D11 with A09 as existing input. Local lane `n1/research/overlap_formal_center_sector_20261230/port_map/`, isolated branch `local/1655-port-map`. The archive receipt gives the output commit and trees. First missing inputs are a valid toron good-set estimate for the physical comparison and a pressure argument with no strictly negative reference bias. [MAP.md](MAP.md) locates these at the declarations. This is supplier work, with no assessment action.

**Attribution.** Human operator Renko6626 as recorded on the issue. The assigned batch identifies OpenAI Codex GPT-6.3-Astra. The session identifies OpenAI Codex based on GPT-6 and exposes no independent build identifier for that suffix. Work by this port-map Codex agent on 2026-12-29 UTC. The same-family Codex `blocking` agent separately traced the two biases, cost measures, frame counts and scalar cut reduction. The `registry` agent supplied the isolated proposal, validation code and schema checks. Technical review is described in [REVIEW.md](REVIEW.md). None of this is a distinct-family score approval.

## Fixed inputs

| Source | Commit | Git tree |
|---|---|---|
| [Main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d) | `2132234d97c878a75827fbc268fe8642d228f42d` | `967f700802ecee881992ac170871f40dbf43e6eb` |
| [P, frozen](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5) | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | `e8df6fc3b0e18f4d3445a6c61b0649a72366b286` |
| [D, upstream](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0) | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | `91795db484ac3175bc4de69403ee9ddd356db381` |
| [L, later comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/8757e63716e14272c5301d99d98d2c37ea8e71e3) | `8757e63716e14272c5301d99d98d2c37ea8e71e3` | `f8e7acfc19cf385c5b570c43f77910f548869e8c` |

The live issue, [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907), [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639), repository instructions and original evidence are inputs. `source.json` records the per-file digests at these commits, all nine dependency revisions, and entire donor and assembly digests, excluding .git and .lake. The latter are SHA-256 over sorted relative paths, each line consisting of the file SHA-256, two spaces, the path and a newline. The 91-path comparison isolates five changed entries between P and L. It is a selected set. The lexical import counts include each target and use a simple comment-stripping scan. They are diagnostics, not Lean elaboration or a proof of minimal dependency.

A final read-only fetch found main at `fa2570c4ae00f0642eebfcf563eb750bad8ab5b1` (tree `89be6da9b65b714d617679800ac7eef2230bcb4e`). Among the pinned input paths recorded for main, only the generated research index changed (directory counts). New adjacent research under PhysicalSelection and PositiveHistory is outside this frozen supplier. P remains the primary port input and L the comparator.

## Working commands and successful replay

The standalone check uses the official `lean-4.19.0-linux.tar.zst` (SHA-256 `6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe`) with Std only. The project requires the official `lean-4.32.0-linux.tar.zst` (SHA-256 `fca846f3588724a38ad19ee40292c67cb7438d7555903372e3308eef795ba516`) and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The release URL pattern is `https://github.com/leanprover/lean4/releases/download/vVERSION/lean-VERSION-linux.tar.zst`. Extract separately with `tar --zstd -xf`. Use Python with `sympy==1.14.0` available in the interpreter or its virtual environment. The replay uses isolated Python. The successful run used Python 3.12.14.

From the lane run the short version as follows. Supply an absolute binary directory. No port, network or Mathlib checkout is needed for this version.

```sh
bash replay.sh /tmp/lean-4.19.0-linux/bin
```

The author used a local clone of the main repository and separate disposable worktrees. These are the retrieval and assembly commands, with shell assignments added to make the paths explicit. The PR ref was fetched twice as it advanced. For reproduction, fetch the immutable commits if absent, and verify each object against the table before assembly. Avoid substituting a moving head.

```sh
main=2132234d97c878a75827fbc268fe8642d228f42d
frozen=f16318c1a7f9c442db24e901d70bd5e6a54a14a5
later=8757e63716e14272c5301d99d98d2c37ea8e71e3
donor=986dd35e0c0c930b90b0cd5886fb066ff7126be0
git fetch --no-tags origin main refs/pull/1639/head:refs/port_map/pr1639
git fetch --no-tags origin refs/pull/1639/head:refs/port_map/current
git worktree add -b local/1655-port-map /workspace/port1655 "$main"
git worktree add --detach /tmp/frozen1655 "$frozen"
git clone --depth 1 https://github.com/yang-mills-group/OpenAI-chiral-20261115.git /tmp/donor1655
git -C /tmp/donor1655 rev-parse HEAD
# If the clone is at a newer revision, fetch and check out "$donor" before assembly.
python3 -I /tmp/frozen1655/formal/port.py assemble /tmp/donor1655 /tmp/assembled1655
git archive "$later" formal | tar -xf - -C /tmp
python3 -I /tmp/formal/port.py assemble /tmp/donor1655 /tmp/new1655
```

Use fresh scratch paths. In particular reserve the temporary formal directory for this run. The pinned assembler was used unchanged in each case. The donor checkout must be clean. In `/tmp/assembled1655`, fetch the package checkouts named by the manifest. The following sequential version reproduces the author's shallow revision fetches, done concurrently here. No dependency update is necessary.

```sh
export PATH=/tmp/lean-4.32.0-linux/bin:$PATH
export XDG_CACHE_HOME=/tmp/cache1655
python3 -I -B - <<'PY'
import json, pathlib, subprocess
for p in json.load(open("lake-manifest.json"))["packages"]:
    path = pathlib.Path(".lake/packages") / p["name"]
    path.mkdir(parents=True, exist_ok=False)
    for args in (["init","-q"], ["remote","add","origin",p["url"]],
                 ["fetch","--depth=1","--no-tags","origin",p["rev"]],
                 ["checkout","--detach",p["rev"]]):
        subprocess.run(["git",*args],cwd=path,check=True)
PY
lake build Mathlib.Data.PNat.Notation
LEAN_NUM_THREADS=4 lake build Mathlib.Data.PNat.Basic Mathlib.Data.Fintype.BigOperators Mathlib.Data.Complex.Basic
```

The last build finished successfully with 936 jobs in this run. It also built Mathlib.Algebra.Order.Field.Basic and Mathlib.Tactic.Ring. Return to the lane for full supplier replay. If using the bundled files outside Git, supply a separate main checkout with the pinned registry, original coordination dependencies and P and L Git objects available as argument 3.

```sh
bash replay.sh /tmp/lean-4.19.0-linux/bin /tmp/lean-4.32.0-linux/bin \
  /workspace/port1655 /tmp/donor1655 /tmp/assembled1655 /tmp/new1655 > replay.txt 2>&1
```

Exit 0. The log records compiler versions, all axiom reports, symbolic calculations, exact assembly hashes and registry checks. The standalone modules compile twice using `lean -DwarningAsError=true -o …`. There are 16, 8 and 4 audited theorems respectively. The axiom checker permits only propext, Classical.choice and Quot.sound and the log includes the exact set for every result. There are no proof holes or added axioms in the delivered modules.

The in-memory clients use `lake env lean -DwarningAsError=true --stdin` with the supplier objects on LEAN_PATH. `source_client.py` checks the whole-file digest before reading the numbered declarations from the assembled project in their original namespaces. It adds the required section parameters and opens. It never writes the assembled fragments to a distributable file. `PinCore.lean.in` checks seven theorems against P with Mathlib's actual positive integer notation. `PinClient.lean.in` checks 14 against P and the same 14 against L, using P's project environment and the identical dependency revisions. These are declarations from verified source slices. Other upstream imports, instances and downstream proof scripts were not checked by this client.

The extended client uses the actual complex `zp`, key, slot, axis, hat, doubled side, hangar, patio and bank declarations. `zp_counter` refutes the exact proposed injectivity. `stripe_counter` applies to any real size vanishing at complex zero, in particular the norm. `bankC_wrong` addresses the real cast of the finite count after the measure-count reduction in Leaves. The use of measure.count on a finite universe is the mathematical bridge. The modular loop model for `toron_counter`, the conditional real estimate and the pressure inequalities have separate hand arguments in the notes. No full port elaboration or analytic estimates are certified by this replay.

After surrounding imports are repaired, `python3 -I -B source_client.py ASSEMBLY SUPPLIER_OBJECT_DIRECTORY --full` is a proposed direct-import test. Generate the three 4.32 objects in dependency order as in replay.sh. This mode remains unverified. It imports YM.CF.Sods.Knot and YM.CF.BPress.House.Labels directly. The former contains precisely the impossible injectivity proved false in the slice. Keep the correct statements and retire the false ones before attempting integration.

## Failed paths preserved

* On P, `lake exe cache get` for the Mathlib imports of YM.CF.Matter.Mass failed on HTTP CONNECT 403. Zero of 3,008 cache entries were recovered. A retry also saw 403 and a missing temporary curl.cfg. The requested module list was Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order, Mathlib.Analysis.Matrix.Order, Mathlib.Analysis.SpecificLimits.Normed, Mathlib.LinearAlgebra.Matrix.Trace, Mathlib.LinearAlgebra.UnitaryGroup, Mathlib.MeasureTheory.Measure.Haar.Basic, Mathlib.RingTheory.RootsOfUnity.Complex, Mathlib.Tactic.Module, Mathlib.Tactic.NoncommRing, Mathlib.Tactic.Ring and Mathlib.Topology.Algebra.Star.Unitary.
* `LEAN_NUM_THREADS=4 lake build YM.CF.Matter.Mass` began compiling from source. I stopped that large attempt after its progress indicator reached 624/664 on a still-growing graph and compiled the smaller dependency set above. The number 664 was not a final job count.
* Direct `lake env lean -DwarningAsError=true` invocations on `YM/CF/BProof/Bias/Leather.lean`, `YM/CF/BPress/Lilac/Reveal.lean` and `YM/CF/BPress/Manna/Leaves.lean` stopped at line 1 on missing YM imports. This is why the declaration audit distinguishes falsified statements, source-reading observations and build output. No end-to-end negative compilation claim is made.
* Development of the extended slice initially hit a redundant simp argument and a missing Fintype for residual pairs. Removing the unused hint and transporting the bank Fintype through the proved equivalence resolved them. Only successful axiom traces enter replay.txt.

## Integration boundary

`python3 -I -B registry/verify.py /workspace/port1655` validates a 43-to-44 task candidate with published=True in memory, checks twelve pinned source blobs and runs `git apply --check` only. `registry/proposal.patch` is unapplied. A later integrating maintainer should reconcile against the receiving registry first. For L's repository policy, after committing approved research content, run `python3 -I -B docs/maintenance/research_index.py` and then `python3 -I docs/maintenance/classify_research.py`. The latter uses HEAD. Those shared outputs are deliberately left to approved integration. No write to GitHub or remote branch has been made.
