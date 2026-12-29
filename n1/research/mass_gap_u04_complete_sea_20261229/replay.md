# Reproducing the complete-line calculation

[Results](README.md) · [Proof scope](scope.md) · [Inputs](inputs.json) · [Checker](verify.py)

Use Python 3.11 or newer and Lean 4.19.0 at `6caaee842e94`.
Use the package revisions in the
[formal Lake project](../mass_gap_formal_20261227/lake-manifest.json).
Build the external libraries of that project before replay.
Run these commands in the directory containing this file.

```sh
python3 -I -B -W error verify.py --git --sources-only
python3 -I -B -W error verify.py --git --finite-only
python3 -I -B -W error -u verify.py --git --lean-only --jobs 2
```

Omit the mode switch for a combined run. The Git check needs
[the input commit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/1a226944e8b074811350af4694e75e5d7d5790e5).
Without `--git` the verifier still checks SHA-256 of the
manifest and of each input. Use `--project PATH` for a prepared
external Lake project with the same compiler, manifest and
dependency revisions.

## What Lean checks

The inventory has 175 imported sources and 1,083 upstream
axiom reports. The 46 local modules have 206 theorems and
25 other named declarations in the audited syntax. The
checker reads imports from the source and requires equality
of the manifest with the actual dependency closure. It
checks names of the local declarations and their individual
`#print axioms` commands.

The replay starts with an empty directory. The search path
has this directory and the external packages. It excludes
the project's compiled `XuGap` directory. All 221 sources
are elaborated using `lean -j1 --trust=0`. Four additional
clients each import every new module, repeating the 231
local reports in disjoint batches of at most 60. Missing
reports, duplicate reports, warnings and unexpected output
fail the check. The permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`. This audits proof
dependencies within the specified environment. Scientific
identification of the inputs is a separate question.

## Exact finite controls

[check_complete.py](check_complete.py) uses a basis of all
256 exterior masks on eight slots. It evaluates a raw
coefficient by taking the Pfaffian of its complement with
the sign of the shuffle. The right contacts then center
each occupied pair. An independent update appends available
pairs at the requested mass. The script compares the two
constructions in every degree. Examples include rational
changes of basis, repeated heights, a full kernel and four
kernel slots in either chirality. The signed derivative is
checked against the coefficient polynomial. All arithmetic
is rational.

[check_retained.py](check_retained.py) uses these matrix
fixtures with complex rows. It performs the exterior expansion
directly, keeping exact Gaussian integer numerators after
clearing the denominator of each ket. It enumerates output
occupations and assignments of input positions. For an
inequality with square roots it uses the exact diagonal
lower bound on the square of the sum or a downward rational
enclosure by integer square roots. The event test verifies
the pairwise inequalities for the cross terms of the
integrated Cauchy bound.

| Test | Checks | Additional controls |
|---|---:|---|
| Complete lines | 15,312 | 17 nonzero signed readings on zero-vacuum inputs. Changing the contact sign, dropping the last pair, reversing a pair sign or omitting the rescaling each changes an example. |
| Retained coefficients | 51,963 | 75 strict norm inequalities at positive mass, four nontrivial retained vectors with zero empty reading, and nonzero second differences. |

The controls use algebraic overlap blocks. They test the signs
and finite statements and do not sample an interacting
lattice or certify scaling estimates.
