# Replaying the original-link calculation

[Results](README.md) · [Scope](scope.md) · [Verifier](verify.py) · [Pinned inputs](inputs.json)

Use the directory containing this file. The input revision is
[1b61978bdb2bf2f1efd9f28c349be5e62a922969](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/1b61978bdb2bf2f1efd9f28c349be5e62a922969).
Use Python 3.11 or newer, Lean 4.19.0 at `6caaee842e94` and the
package revisions in the
[formal project's Lake manifest](../mass_gap_formal_20261227/lake-manifest.json).
Prepare the external libraries of that project first. Its local
`XuGap` build artifacts are never added to the proof search path.

```sh
python3 -I -B -W error verify.py --sources-only --git
python3 -I -B -W error verify.py --finite-only --git
python3 -I -B -W error -u verify.py --lean-only --git --jobs 2
```

Omit the three mode switches for the combined replay. Use one
worker on a memory-constrained machine. The optional `--git` check
needs a full clone containing the input revision. Without it the
verifier still checks the input manifest digest and every input file digest. The
Git check additionally compares individual object IDs with the
pinned tree. A prepared external Lake project
can be supplied using `--project PATH`. The project must use the
same manifest, compiler and dependency revisions.

## What the checker enforces

The verifier walks the imports from the local files and requires
the full closure. The [manifest](inputs.json) has 103 inputs from
the original occupied and measure calculation, 31 from the measured
Ward calculation and one from the residual-stage source. Together
these request 958 axiom reports. The new 64 modules contain 345
theorems and 440 explicitly audited declarations in all.

Every local file has its own `#print axioms` commands. The scanner
checks the written declarations including structures, definitions
and named instances. This inventory check covers the declaration
syntax used here. Lean itself parses and elaborates the files. The verifier
compiles all 199 sources into a new temporary directory using
`lean -j1 --trust=0`. It then constructs eight new clients which
each import all 64 files and repeat the 440 local reports in
disjoint batches. A missing report, additional output, kernel
error, warning or dependency outside `propext`, `Classical.choice`
and `Quot.sound` fails the check.

## Two finite controls

Both scripts use Python rational arithmetic and explicit failure
checks. They require no numerical library.

* [check_spectrum.py](check_spectrum.py) makes 2,295 checks on exact
  finite overlap blocks. These include nontrivial rational changes
  of basis, repeated and null singular spaces, the two choices for
  the fine contact, the signed paid pair, and bordered Pfaffians
  compared with a single empty coefficient times the pairing.
* [check_history.py](check_history.py) makes 1,815 checks on finite
  joint draws. They test the projected marginal, the changed rows
  on both ends, threshold equality, signed subwords and integrated
  bounds. The data distinguish an extra vacuum factor, a missing
  denominator, and strict versus inclusive cuts.

The finite tests check conventions and catch regressions. They
supply no large-volume or cutoff estimate. For the hypotheses
needed to apply the limiting result, see [passage.md](passage.md).
