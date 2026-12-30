# Reproduction, inputs and scope

[Task and mathematical claim](README.md) · [Source interfaces](interfaces.md) · [Hashes](pins.json) · [Lean and symbolic output](replay.txt)

## Pins

| Input | Git commit | Git tree |
|---|---|---|
| [Main basis](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d) | `2132234d97c878a75827fbc268fe8642d228f42d` | `967f700802ecee881992ac170871f40dbf43e6eb` |
| [Frozen port P](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal) | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | `e8df6fc3b0e18f4d3445a6c61b0649a72366b286` |
| [November donor D](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0) | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | `91795db484ac3175bc4de69403ee9ddd356db381` |
| [Later port L](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/8757e63716e14272c5301d99d98d2c37ea8e71e3/formal) | `8757e63716e14272c5301d99d98d2c37ea8e71e3` | `f8e7acfc19cf385c5b570c43f77910f548869e8c` |
| Sibling pfaffian | `b052ad2d600422a39d28ff89a068b74c13c8c0de` | `107c3cb5267cb9b1d944ebf92c5cbbdc157573cf` |

The sibling lane tree is `32c76aa8c37427a9606dbdf83c8e3dfc2ae71874`. Its exact ZIP SHA-256 is `ba81f9980e1c22fcfdd7ca7e8575d2dc829b3174a9fa7dddcba015071a8ba1bd`. The Library text `libfile_fde3_f-2b73397c62b08191baaa8e7d1c9323d2_ac4d8ffdf50881918bae4c0128691740` was read in windows, joined and decoded, then checked against this digest and the archive manifest. The ZIP includes an unchanged dependency copy outside the lane. Replay extracts only the three verified Lean inputs to a temporary directory.

The final read-only fetch at 20:33 UTC on 2026-12-29 found main `e2626ba05867d737cdfd5a6bf0c4c466e6c7a78a`, tree `8822c88bca76a268e221a3f5f4dd99e4ee536123`. Only the generated research index changed among the 13 recorded base inputs. The PR still pointed to L.

The task branch `local/1655-actual-pf` starts at the main basis. An earlier read-only fetch during this lane found main `1a226944e8b074811350af4694e75e5d7d5790e5`, tree `043a264c2548103716bdaf34567dfd73e808c99e`, and PR #1639 at L. The original named D11 and regulator inputs remain applicable. Adjacent PhysicalSelection and PositiveHistory activity stays outside this lane. P to L changes 49 paths under `formal/` including the pressure program. All 42 selected assembled hashes agree between P and L. These cover 39 local YM sources in the combined dependency scan and the three project metadata files. Only `Matter/Rep`, `Matter/Pair`, `Matter/Mass`, `Matter/Anomaly` and `Lattice/Slow` differ from D in that selection. The entire 18-module local YM import chain of `YM.CF.Fock.Laplace` has the same file bytes at D, P and L. The comparison is scoped to the recorded list.

## Environment and operations

Use official Linux Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, archive SHA-256 `fca846f3588724a38ad19ee40292c67cb7438d7555903372e3308eef795ba516`. The original YM project requires this version. This client makes no claim of running under Lean 4.19. The pinned sibling remains unmodified. Python 3.12.14 with SymPy 1.14.0 was used here. No extra Lean axioms, admitted proofs, generated dependency substitutes or unlicensed upstream text are distributed.

I used a disposable donor checkout at D, frozen worktree at P and the supplied assembly script. The comparison L used a separate archive of its formal directory. Use absolute paths to clean local checkouts, new targets and the directory of this lane. These shell commands describe the assembled inputs and the source build.

```sh
export PATH=/tmp/lean-4.32.0-linux/bin:$PATH
export XDG_CACHE_HOME=/tmp/cache1655
python3 -I /tmp/frozen1655/formal/port.py assemble /tmp/donor1655 /tmp/assembled1655
python3 -I /tmp/formal/port.py assemble /tmp/donor1655 /tmp/new1655
cd /tmp/assembled1655
```

All nine package working trees match the tracked files at the manifest's exact revision. On this machine those commits were fetched individually with shallow Git fetches into the package directories. For a fresh assembly with no existing package directories, the following is an equivalent bootstrap. It uses the verified project manifest only. A trusted environment with the exact pinned working trees may skip this step.

```sh
python3 -I -B - <<'PY'
import hashlib, json, pathlib, subprocess
data = pathlib.Path('lake-manifest.json').read_bytes()
if hashlib.sha256(data).hexdigest() != '357c14078b3355546494d9a1b9a48fc3759fd2ccc15d0adb9ca59a1ac7a83826':
    raise ValueError('Unexpected manifest')
for item in json.loads(data)['packages']:
    path = pathlib.Path('.lake/packages') / item['name']
    path.mkdir(parents=True, exist_ok=False)
    def git(*args):
        subprocess.run(['git','-C',str(path),*args],check=True)
    git('init','-q')
    git('remote','add','origin',item['url'])
    git('fetch','--depth=1','--no-tags','origin',item['rev'])
    git('checkout','--detach',item['rev'])
PY
```

The first small builds here included `Mathlib.Data.PNat.Basic`, `Mathlib.Data.Fintype.BigOperators` and `Mathlib.Data.Complex.Basic` (936 jobs), then `LEAN_NUM_THREADS=1 lake build Mathlib.Data.Matrix.Mul Mathlib.Data.Finset.Sort` (989 jobs). `LEAN_NUM_THREADS=1 lake build Mathlib.LinearAlgebra.Matrix.Notation` succeeded (1,213 jobs). A direct way to prepare all finite-mode imports from an empty build directory follows.

```sh
LEAN_NUM_THREADS=4 lake build Mathlib.Data.Matrix.Mul Mathlib.Data.Fintype.Powerset \
  Mathlib.LinearAlgebra.Matrix.Defs Mathlib.Algebra.Module.LinearMap.Defs \
  Mathlib.Data.Nat.Factorial.Basic Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Finset.Basic \
  Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Complex.Basic Mathlib.Tactic.Ring \
  Mathlib.LinearAlgebra.Matrix.Notation Mathlib.Tactic.FinCases
```

For the full client these additional source targets were built in the disposable project

```sh
LEAN_NUM_THREADS=4 lake build YM.CF.Fock.Laplace > /tmp/fock1655.log 2>&1
LEAN_NUM_THREADS=2 lake build YM.CF.Lattice.Slow YM.CF.Lattice.Overlap > /tmp/pf-lat.log 2>&1
LEAN_NUM_THREADS=2 lake build YM.CF.Lattice.Anti > /tmp/pf-anti.log 2>&1
LEAN_NUM_THREADS=3 lake build YM.CF.Matter.Mass > /tmp/pf-mass.log 2>&1
```

Replay in the lane runs `lean -j1 -DwarningAsError=true` with fresh objects and absolute paths for the project and its dependencies. Each theorem and a few additional declarations are audited. The script rejects unexpected output or any axioms beyond `propext`, `Classical.choice`, `Quot.sound`. It next runs `python3 -I -B exact.py`. Optional arguments check extra working-tree bytes. A base checkout at this result commit also works because none of its checked inputs changed.

```sh
cd /workspace/pfclient1655/n1/research/overlap_formal_center_sector_20261230/actual_pf_client
python3 -I -B replay.py /tmp/assembled1655 /tmp/pfin1655.zip --base /workspace/pfclient1655 --donor /tmp/donor1655 --port /tmp/frozen1655 --later /tmp/new1655
python3 -I -B replay.py /tmp/assembled1655 /tmp/pfin1655.zip --base /workspace/pfclient1655 --donor /tmp/donor1655 --port /tmp/frozen1655 --later /tmp/new1655 --direct
```

Only the second replay requires the complete YM module. The first mode has a distinct output label. For verification from the delivery ZIP use its `dependencies/pfaffian.zip` in place of `/tmp/pfin1655.zip`.

## Build results and failed attempts

**The original direct import succeeded.** Fresh replay checked 181 theorem declarations and 188 axiom lists. These include 20 finite-template theorems and 44 theorems in the four direct modules. The 188 lists also include one local definition and six imported theorems. The signed coefficients, 48 anticommutators and 256 source/occupation pairs passed the exact symbolic tests. The four source builds completed with 3,036, 3,041, 3,045 and 3,036 Lake jobs respectively. These are overlapping graphs. [build.json](build.json) records completed jobs, compiled YM modules, diagnostic counts and raw local log hashes. Upstream linter warnings were preserved in the local build logs, with none reproduced as source text here. The separate consumer replay treats warnings as errors. The full run in [replay.txt](replay.txt) includes both the in-memory definition check and direct imports. Unlike the initial diagnostic below, it checks the statements and proofs against the original project.

* Prior cache requests for the broader matter target recovered none of 3,008 entries from the official Mathlib caches (HTTP CONNECT 403). This wave also tested `lake cache get --service=reservoir --repo=leanprover-community/mathlib4 --rev=81a5d257c8e410db227a6665ed08f64fea08e997 --mappings-only` from the package directory. The official Reservoir endpoint returned CONNECT 403, curl exit 56, including on retry. The official GitHub release API listed no Mathlib build asset at v4.32.0. No access restrictions were bypassed. I switched to a bounded source build.
* The first `lean -j1 -DwarningAsError=true Direct.lean` attempt stopped at `Direct.lean:1:0: error: unknown module prefix 'YM'`. [initial-import.txt](initial-import.txt) preserves the original diagnostic. This is a missing object dependency before statement checking.
* During local development, an overlapping template marker, ambiguous Finset lemmas, incorrect names for the choice and matrix-extensionality lemmas, and insufficient simplification of closed numeral tests failed. Further elaboration required unfolding the Wilson increment and H0 for zero-error estimates, distributing the scalar in the half-overlap and proving equality inside each hop before applying the jump. These were corrected in the producer or the proofs. No failed object files enter the replay.

## Review and integration

The operator is Renko6626. The batch is labeled GPT-6.3-Astra in the assignment. This session identifies OpenAI Codex based on GPT-6 without a separate verifiable suffix. This lane's Codex agent produced the ordered adapter, matrix exponential, uniqueness, mass polynomial, flattened specialization, direct consumer, pinning, replay and documentation. The same-family `audit1655` agent supplied Coordinate, `blocking` supplied Charge and reviewed the signs, half normalization, entry action, recursion and direct boundary, then separately checked the actual imported Wilson and lattice specialization against the source conventions, and `registry` supplied Orientation, FullSlots and the independent SymPy checks. This is technical AI review, with no independent-family score approval or human refereeing.

The review flagged the initial absence of a checked comparison on all subsets, the single color-block determinant convention and the difference between fixed and mass-dependent rows. The final scope includes the uniqueness argument, both color signs, and an explicit limit on the fixed-row coefficient formula. The exact tests compare Jordan–Wigner matrices against independent sorted exterior products, complementary determinants and the elementary four-mode Pfaffian. They include a rank-two singular case with vacuum $m$ and saturation $+1$ in field order and $-1$ in left-source order. Two 12-slot metric conventions and two-site signs are checked separately. No fixture is identified as a physical field.

This is a standalone branch. The maintainer may import the small modules in dependency order and the original-project consumer after an independent review. Keep the sibling's exact `Majorana`, `Ordered` and `Laplace` modules importable, or change those imports consistently at integration. A future integrator should apply the then-current AGENTS and PR rules. L adds `python3 -I docs/maintenance/classify_research.py` after `python3 -I -B docs/maintenance/research_index.py`. No shared files were regenerated. No issue, PR, grade, ledger, ownership, article, remote or maintainer-port mutation was performed.
