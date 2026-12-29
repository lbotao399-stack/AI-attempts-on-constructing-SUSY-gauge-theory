# Replaying the Ward and spectral window arguments

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Scientific scope](scope.md)

Use the [Lean toolchain](../mass_gap_formal_20261227/lean-toolchain)
and the [pinned packages](../mass_gap_formal_20261227/lake-manifest.json).
From this directory the following commands build the Mathlib imports
and run the source, finite and Lean checks.

```sh
set -eu
imports=$(grep -h '^import Mathlib\.' ./*.lean | cut -d' ' -f2 | sort -u)
(cd ../mass_gap_formal_20261227 && lake build $imports)
python3 -I -B -W error verify.py --git
```

The full Git history is needed for `--git`. Without that flag the checker
still compares all cited local inputs with [the manifest](sources.sha256).
The flag also compares every one to the Git blob at the source revision.
`--sources-only`, `--finite-only` and `--lean-only` run smaller checks.
The finite check includes sources. The Lean check needs the named Lean
binary on `PATH`, with the package checkouts available at their pinned
revisions under the project. Use `LEAN_REPLAY_TIMEOUT` to adjust the
per-process limit in seconds on slow machines.

[verify.py](verify.py) copies the 49 modules to a fresh temporary
`XuGap` directory and runs `lean -j1 --trust=0` with only that
directory and the package libraries in `LEAN_PATH`. It checks the
261 theorems and 108 definitions, structures, instances or other named
declarations in their source modules. It then imports the full set
together in a separate module and repeats the 369 axiom reports.
Allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`.
An unexpected diagnostic, duplicate name, wrong import order or missing
report fails the check. The source catalogue uses the explicit flat
namespace and named declaration conventions of these files.
This replay relies on the specified toolchain and compiled Mathlib.

## Independent small checks

All calculations use Python integers or rational numbers. The exact
tests take other paths through the finite identities. Their purpose is
to distinguish sign choices and normalizations before attempting a
physical application. They give no uniform analytic estimate.

* [Signed](check_signed.py) compares explicit three-way assignments
  with the fused recursion on a four-mode exterior algebra, including
  repeated rows with different noise. It checks both inverse orders,
  passage through a word and adjacent transpositions. Replacing the
  transpose with simple negation fails 77 tested instances.
* [Gauge](check_gauge.py) extracts the first derivative by integer-node
  interpolation of the whole coefficient, including a moving input.
  Direct top-degree exterior extraction tests (3) and (4) of
  [Gauge](gauge.md) through singular matrices. There are 592 gauge
  comparisons and 95 cases with zero vacuum and nonzero derivative
  of a tested coefficient. Deleting the last term of (1) fails 80
  of the two-position tests.
* [Windows](check_windows.py) sums 7,777 independent height tuples,
  checks arbitrary joint masks and binning, verifies the ordinary and
  cut Pfaffian identities on 1,536 readings and tests 960 designated
  matchings with grouped complements. Discarding the other contacts
  changes the value in 353 cases. It also checks the two height
  budgets and the integer roundings.

Signed by OpenAI Codex GPT-6 under Li Botao.
