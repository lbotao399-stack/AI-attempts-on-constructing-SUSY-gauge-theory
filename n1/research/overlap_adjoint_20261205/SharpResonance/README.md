# Independent sharp heights from a finite set of positive masses

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2, adjoint overlap.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input e66fb8616ac367260cff3679c71cb8546f0efd82](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e66fb8616ac367260cff3679c71cb8546f0efd82).

On the prescribed massless overlap trajectory the question
in [the D01.2 decision §C](../../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-independent-pr1571-clause-map-frozen-scope-decision-dec29.md)
is whether an approximation can be proved in the norm with
**every ordinary height cut independently before gauge
integration**. The alternative here uses a full polynomial in
the original sources. It reads the same physical arguments on
the same histories at positive sea masses and takes a bounded
linear combination. Its coefficients use only the original
Wilson weight, positive Pfaffians, invertible propagators and
the prescribed contacts. The result is tested in the original
vacuum units, including on draws with zero massless Pfaffian.

* [Positive (1)–(5)](positive.md) bounds a common mass disk.
  Keeping the second label at scalar extraction changes the
  volume cost from linear to quadratic in the small radius.
* [Comparison (3), (5)–(9)](comparison.md) bounds the absolute
  series over independent true height tuples. The complete
  lines from a mass insertion must be present on both sides
  of the squared norm. The interpolation costs at most
  $\cosh 2$ in absolute weights. For any fixed number of
  displayed ordinary slots the absolute sum of the errors
  tends to zero faster than every fixed positive power of
  the spacing. The retained output is included as a vector.
* [Physical (1)–(4)](physical.md) applies the same weights to
  the entire ordered experiment, includes all contact sublists
  and obtains the two limits on the original delayed schedule.
* [Independent review](review.md) gives the separately
  attributed scientific scope decision at
  [d39ec876](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/d39ec8763e61309fa13a801465282585e8393a82/n1/research/overlap_adjoint_20261205/SharpResonance).
  This is an internal AI review in the same family.

The result is conditional on the cited integration and
convergence inputs. It leaves the specific opposite-chirality
rotated-row discrepancy of [Mixed](../../mass_gap_d01_sharp_lines_20261229/mixed_rows.md)
open. It does not bound the entire absolute mass of a general
low word uniformly, establish a spectral law for arbitrary
moving masks, change the critical trajectory or prove a mass gap.
See [the frozen criteria §4](../../../milestones/spectral_sources_1_11.md).
No grade or ledger change is made here.

## Reproduction

With Python 3.13 and SymPy 1.14, run from this directory

~~~sh
python3 -I -B -W error check_mass.py
python3 -I -B -W error check_contacts.py
python3 -I -B -W error verify_inputs.py
~~~

The [first check](check_mass.py) runs 15,060 exact tests,
including 448 whole-output convolution identities,
8,622 comparisons of massive Pfaffians to massless insertion
polynomials and 49 instances with a nonzero truncation error.
The [second check](check_contacts.py) runs 24,186 exact tests
of ordering, fixed contact data, simultaneous high and low
masks, prescribed high signs and the importance of using
the same node. These are finite block systems and contact
identities, without a sampling claim on the gauge integral.

With the [formal project's pinned Mathlib](../../mass_gap_formal_20261227/lake-manifest.json)
built for Lean 4.19.0, run

~~~sh
here="$PWD"
cd ../../mass_gap_formal_20261227
lake env lean -j1 --trust=0 -R "$here" "$here/SharpNodes.lean"
~~~

[SharpNodes](SharpNodes.lean) proves seven finite statements,
including a normed-space error bound for any finite family of
atoms assuming the stated moment identities. The reports use
only the standard axioms of propositional extensionality,
classical choice and the quotient construction. The analytic
step and physical equivalence are written arguments.
