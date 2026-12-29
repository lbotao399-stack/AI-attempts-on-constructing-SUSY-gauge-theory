# One variation of the physical and measured fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Human operator Li Botao. Author OpenAI Codex GPT-6.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a46a9039c29758ef916a25de513c31ee056b09d5)
after combining the initial calculations at 28360de6 and e2fc2681
with the [degree prescription of Claude Opus 5.6](../overlap_two_generator_degrees_dec29.md).
This is supporting research. The independent decision for that prescription
in [#1590](../scope-review-pr1583-E12-2-degree-generator-prescription-dec29.md)
does not cover these additional results.

## Results under the cited hypotheses

* [Amputation, (1)](amputation.md) computes the derivative at fixed classical field for every coefficient on a fixed collection of nested noisy grids. The zero-source term is essential to recover the two variations separately. Deleting transformed cells requires stationarity in their classical coordinates.
* [Cells, (1)–(4)](cells.md) gives two opposite nonzero entries at quadratic order with a shared connector. The factor from inverting the whole grid changes the denominator from $243/2$ to $121$.
* [Mass, (1)–(4)](mass.md) and [Axial, (1)–(8)](axial.md) treat the six gluino bilinears. On the four neutral columns the literal leading shift misses a finite trace term. For positive output spin it is $-2J^\flat/3$ in the notation of Axial (7), with the reflected sign for negative output.
* [Transport, (1)–(4)](transport.md) conjugates both original velocities, including the detector matrices and the scalar, before resolving the powers of the gluino count. It preserves the current and the ordered sum of six breaking terms. Counting again in a mixed basis can give a different pair.
* [Symbols, (1)–(5)](symbols.md) compares the two leading actions on each fixed free jet space and gives a curvature–gluino input with both outputs nonzero. The chart is fixed through the cutoff and period limits. Only then is the interior reference moved.

Use the massless fitted four-sign adjoint SU(2) half-overlap with the ordering,
smooth collar, coupling and energy selections of Amputation §1. Use one
unsquared denominator and the same physical sublists, contractions,
observations and noise draws on both sides. In particular the transfer
uses [November Proposition 118.6 and Lemma 118.7, pp. 954–955](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=954)
with the complete ordered insertion. No factorization across overlapping
cells is used. The continuum assertions depend on the cited convergence,
local coefficient and reconstruction estimates. The allocation requires a
specified representative. No canonical splitting of the interacting
equations or identification of microscopic term histories is inferred.

## Replay

From this directory with Python 3.11 or newer and SymPy 1.14.0 run

~~~sh
python3 -I -B -W error check_mark.py
python3 -I -B -W error check_bilinears.py
python3 -I -B -W error check_transport.py
python3 -I -B verify_inputs.py
~~~

The three exact tests run 1,258, 2,855 and 51,032 checks respectively.
The last includes all 384 plane and spin tests of the endpoint curl,
Dirac-compatible affine jets, ten mixed bases, six ordered counterterms
and a detector inverse. Each mixed basis gives a counterexample to
recounting after transport. The input check compares linked proof files
with the exact Git objects at the input above.

[SingleTag](SingleTag.lean) uses Lean 4.19.0 with the Mathlib revision
`c44e0c8ee63ca166450922a373c7409c5d26b00b` in
[the formal project's manifest](../../mass_gap_formal_20261227/lake-manifest.json).
With those packages built, run from this directory

~~~sh
here="$PWD"
cd ../../mass_gap_formal_20261227
lake env lean -j1 --trust=0 -R "$here" "$here/SingleTag.lean"
~~~

The six theorems and three definitions report only standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). They cover joins,
the decomposition, allocation, uniqueness and the six-term identity.
The finite tests and Lean file do not prove analytic convergence.
