# The small-region bound on the field net

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
covers the adjoint overlap construction. Shaoyang Guo operated this
AI-assisted formalization and replay with GPT-6.3 Astra on 28 December
2026 (UTC+8). This supplement combines the
[98 local bounds modules](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/908ffe611c10de786df46200393f6d0b149be677)
with the
[ball estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/51a7771af59b0ac58b00a91508f44b005a9c5887/n1/research/mass_gap_formal_20261227/XuGap/BallSmall.lean)
and the later
[compressed flow](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/145d1c7572973aab13afc3c25e23c8fba4a1eb74/n1/research/mass_gap_formal_20261227/XuGap/LiftFlow.lean).
The question is whether the observation required in Appendix D.2 of
[Kai Xu's argument](https://arxiv.org/abs/2612.20720v2) can be obtained
on the same local algebra and energy cuts used for the conditional
gap theorem.

## Result

[BallDensity](BallDensity.lean.in) proves `XuGap.BallComparison.physical_band`.
For $r>0$, $E>0$ and $Er\leq 1$ it constructs `EvenLocalBand` on the
even algebra of the diamond centered at $a$ with radius $r$. It fixes the
separation parameter at 12 and uses `D3.bump` with radii $1/32$ and $1/16$.
No separate `BallObservation`, `WordRead`, spectral representation or
finite-wave approximation is an input.

In the same namespace `uniform_estimate` proves for **every** contraction
$B$ in `F.observations (diamond a r)`, including non-Hermitian ones,

$$
\left\|P_E\left(B-\langle\Omega,B\Omega\rangle 1\right)P_E\right\|
\le C\,Er,\qquad r>0,\quad E\ge 0,\quad Er\le 1 .
$$

`jointCost` is the infimum of the set consisting of `D3.measurementCost`
and $8\,u.\mathrm{cost}(12,\mathrm{bump})$ over all `BallPartition` values $u$.
Both estimates hold for the very same operator before taking the infimum.
The proof gives $0\le C$ and $C$ no larger than any of these constants.
It makes no assertion of strict improvement or attainment.
`measurement` specializes this to `D6.Measurement` for the polynomial net.
It allows the radius to vary with the energy and the center with the radius.

### Assumptions and limits

The inputs are the [sector, translations, generators, fields and charges](../../n1/research/mass_gap_formal_20261227/LocalBounds/Continuum.lean)
on a common smooth domain, energy cyclicity, [strong locality](../../n1/research/mass_gap_formal_20261227/LocalBounds/Common.lean),
[local polynomial variations](../../n1/research/mass_gap_formal_20261227/LocalBounds/LocalPolynomial.lean)
and a strongly continuous representation of $SL(2,\mathbb C)$ by linear
isometries satisfying the translation covariance in `physical_band`.
The supersymmetry variation of a generator may be a finite polynomial
of smeared generators in the same diamond. `polyNet` keeps the original
bounded algebras. This is the variation hypothesis used in
[the theorem from translations](../../n1/research/mass_gap_formal_20261227/LocalBounds/A2Gap.lean).
An alternative corollary `generator_estimate` accepts `GraphLocal` and
`PointVariations` on the field family.

`BallObservation` requires a strictly positive scaled energy. In fact
`band_positive` applies its definition to zero. The separate `band_zero`
lemma compresses successively smaller positive bands to the zero cut
and gives exact vanishing there. That argument uses no uniqueness of
the ground state. The full `Continuum.Sector` input to the field theorem
does include a one-dimensional ground space.

These implications still require realization of their field, domain and
symmetry inputs for the interacting limit. The ordinary and strict
displacement estimates and nonzero condensate in the gap application
require independent proofs. This check does not establish a physical
mass gap or change the scientific ledger.

### Proof path

1. [SmallRegion](SmallRegion.lean.in) equates the two smooth-domain
   predicates using Hahn–Banach and Riesz representation, compares
   the graph and parity conditions, and constructs the orbit of a
   local contraction. It scales $H$ and the energy cut together,
   restores the original cut $P_E$ and removes the time average.
2. [BallMotion](BallMotion.lean.in) extends the compressed translations by
   the identity on the complement and proves the derivative, commutation
   and null-direction formulas for the actual compression.
3. [BallMesh](BallMesh.lean.in) pairs the left and reflected right meshes.
   Their signed frequencies add before multiplication by $r$. Every
   resulting frequency has norm at most $4Er$. The operator norm limit
   uses the two meshes from the same physical motion.
4. [BallWords](BallWords.lean.in) first smooths in time. Bounds uniform in
   the translate allow compact spacetime smearing on the smooth domain.
   The proof pairs with adjoints there and avoids moving an unbounded
   field through a vector integral.
5. [BallDensity](BallDensity.lean.in) proves the remote commutator on
   finite words and their linear span. The rescaled seminorm of order
   two is at most $(1+64r^2)\|(1+H)^2v\|$. This supplies the required
   approximations from energy cyclicity at order two for each fixed
   $r$. The final estimate is uniform in the allowed radii.

## Reproduction

The branch predates the two new upstream imports. Each `.lean.in` file
above is Lean source. [The client runner](region_client.py) verifies its
hash, appends the public `#print axioms` commands and writes ordinary
`.lean` files to a fresh directory. The sixth file, `Joined.lean`,
imports the full development and the comparison and tests the ten
[conditional gap interfaces](contracts.py).

Run from this branch with both upstream commits available locally. Use
Linux x86-64, Python 3.10 or later and the matching compiler and built
Mathlib below. Export `lean` and `math` as absolute paths to the Lean
executable and Mathlib checkout. Choose a fresh scratch directory per
version. The Xu group needs no October or November donor checkout.

| Mode | Lean release commit | Mathlib commit |
| --- | --- | --- |
| `419` | `6caaee842e94` (4.19.0) | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |
| `432` | `8c9756b28d64dab099da31a4c09229a9e6a2ef35` (4.32.0) | `81a5d257c8e410db227a6665ed08f64fea08e997` |

The following commands build the prerequisite snapshot if a verified
one is not already available. Replace `432` by `419` for the native run.

```sh
set -eu
mode=432
r=lean/replay_432
d=n1/research/mass_gap_formal_20261227
start=0859053e07c8f1e111c2eaa049679992c654756a
finish=145d1c7572973aab13afc3c25e23c8fba4a1eb74
tmp=$(mktemp -d)
mkdir "$tmp/first" "$tmp/input"
git archive "$start" -- '*.lean' lean "$d" | tar -x -C "$tmp/first"
git archive HEAD -- "$r" "$d/LocalBounds" | tar -x -C "$tmp/first"
git archive "$finish" -- "$d" | tar -x -C "$tmp/input"
if test "$mode" = 419
then
  libs="$math/.lake/build/lib/lean"
  for path in "$math"/.lake/packages/*/.lake/build/lib/lean
  do
    if test -d "$path"; then libs="$libs:$path"; fi
  done
  base="$tmp/build"
  PATH="$(dirname "$lean"):$PATH" LEAN_PATH="$libs" \
    python3 -I -B -W error -u "$tmp/first/$d/LocalBounds/verify_bounds.py" \
    "$base" --jobs 4 --threads 2
else
  python3 -I -B -W error -u "$tmp/first/$r/replay.py" xu "$tmp/build" \
    --lean "$lean" --mathlib "$math" --jobs 4 --threads 2
  base="$tmp/build/xu"
fi
```

For an existing build set `base` to the matching output above, and
retain the `finish` archive in `"$tmp/input"`. Both steps require fresh
output paths.

```sh
python3 -I -B -W error -u "$r/regions.py" --mode "$mode" \
  --lean "$lean" --mathlib "$math" --base "$base" \
  --parent "$tmp/input/$d" --out "$tmp/inc" --jobs 4 --threads 2
python3 -I -B -W error -u "$r/region_client.py" --mode "$mode" \
  --lean "$lean" --mathlib "$math" --base "$tmp/inc" \
  --out "$tmp/checked" --threads 4 --native-jobs 4
cat "$tmp/checked/verified.json"
sha256sum "$tmp/inc/public.json" "$tmp/checked/client.json"
```

### Compare the saved runs

Set `native` and `modern` to the two scratch directories used above.
[The comparator](compare_regions.py) checks the saved inputs, the six
client sources and logs, the ten applications, the full theorem
inventories and the public names, module origins and sorted axiom sets.
The native inventory is also checked against the safe declaration totals.
This step reads saved evidence and does not invoke Lean.

```sh
python3 -I -B -W error "$r/compare_regions.py" \
  "$native/inc" "$native/checked" "$modern/inc" "$modern/checked"
```

The recorded result was `PASS 2879 public declarations, matching modules and axiom sets, 10 interfaces`.
Separate negative tests rejected all 16 mutations, including a dropped
empty module, a duplicated interface, an unsupported proof dependency
and a reassigned native declaration ordinal.

## Verification record

Each run used only project objects checked in the corresponding earlier
replay or rebuilt from source. The [incremental runner](regions.py)
checks the base input manifest and every original module's log and
object hash. Starting from the respective `0859053e` replay, it copies
230 unchanged objects. It rebuilds the 42 new modules, the changed
`XuGap` import, all 85 affected `LocalBounds` modules and `AllBounds`.
The dependency closure therefore has 359 modules before the six client
files. The two upstream imports contribute 165 additional public reports.

The recorded builds used 26 jobs with 8 threads per job for this step.
4.19 used the native sources. 4.32 used the [base adaptations](edits.jsonl),
[30 further exact substitutions in 10 new files](region_edits.jsonl)
and `-Dbackward.isDefEq.respectTransparency=false` during elaboration.
The five comparison modules and the interface file used identical
Lean text on both releases, `--trust=0` and 10 threads, with no backward
compatibility flag. The 4.19 environment scan used 176 single-threaded
workers. Use fewer jobs on smaller machines.

The two environments agree on all 2,879 public names and their sorted
axiom sets, including 111 new reports. The ten interface applications
and elaborated type checks also passed. Equality of those reports does
not compare every proof term across versions. Warnings include unused
section variables, local instance diagnostics and deprecated API names.

| Lean | Incremental warnings | Client warnings | Checked constants | Theorems including generated ones |
| --- | ---: | ---: | ---: | ---: |
| 4.19.0 | 0 | 3 | 11,325 | 7,440 |
| 4.32.0 | 341 | 25 | 12,140 | 8,010 |

[Audit.in](Audit.in) checks every project constant in the 4.32 import.
On 4.19 a first blanket scan encountered `lcProof` in a compiler-generated
executable constant. The [native scan](Audit419.in) therefore inventories
all declarations, separating internal executable entries from checked
ones. [The collector](native_audit.py) checks that the shards cover every
ordinal once, including modules with zero declarations. There were
5,299 internal executable entries, including 623 tagged as unsafe axioms.
They are listed separately in `native.jsonl`. A declaration on this path
must be internal and cannot be a theorem. Every safe declaration is
checked for direct unsafe or partial dependencies and local axioms.
On both versions, transitive proof dependencies must lie in
`{propext, Classical.choice, Quot.sound}`. Both scans rejected a test
axiom and a theorem using it through an import. The native scan also
rejected a public unsafe definition.

The native incremental build preceded a change to parse the shortened
name `choice` in logs and compare 4.32 reports with the imported
environment. The final client revalidated all native incremental records
with the published parser and compared the full joint environment with
the printed names and axioms.

| Output | SHA-256 |
| --- | --- |
| Both, `inc/public.json` | `8d912a92021c91539189af336300c27069bf9b8caf586a7302a2c0716a0a8180` |
| Both, `checked/client.json` | `1bfb31712a8e606094f405c66c326493184832652dc2f32640a93c72545b029d` |
| Both, `checked/Joined.lean` | `92211ed29d520d609c65daace79d5a74dd5439e664f882adbb9c6a16244b2b6e` |
| 4.19.0, `checked/audit.jsonl` | `9677dd4187568f79fea3041e0a56b78307abec87639863ef8879c6f3ffef713f` |
| 4.19.0, `checked/native.jsonl` | `917dbefae24c775760e589fd49cf52276f2f1512feece09f9d98124910085d27` |
| 4.32.0, `checked/audit.jsonl` | `338afca98977b1fee29764e60a129bed6a2f9841b7f8b8666d7c4bcaff6ab504` |
