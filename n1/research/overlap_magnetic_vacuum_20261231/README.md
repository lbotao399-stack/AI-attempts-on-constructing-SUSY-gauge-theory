# Strict magnetic vacuum and a pair on a common subsequence

[Group 7 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8251564010) and the [selection question](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8251762581). Operator Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. Lean 4.19.0.

## What is proved

In the adjoint overlap model of `LatticeGap.Magnetic`, for **every finite geometry and every real coupling**, the massless magnetic partition has strictly positive real part. [Strict.lean](MagneticVacuum/Strict.lean) proves

```lean
theorem vacuum_pos (g : Geometry) (β : ℝ) :
    0 < (Magnetic.vacuum g.n β 0).re
```

This is a theorem about the original Haar integral and ordered Berezin functional. It needs no thermodynamic hypothesis. The size of the positive neighborhood may depend on the lattice. It gives no uniform lower bound as the cutoff is removed.

[Division.lean](MagneticVacuum/Division.lean) gives the unit on every lattice. [Functional.lean](MagneticVacuum/Functional.lean) constructs the common periodic functional from its other inputs, with no lower bound on a nonempty insertion.

## What is still an input

For the use of the ring constant in **existence**, replace `TwistedPair` by [Signal](MagneticVacuum/Signal.lean). One can choose a strictly increasing period sequence and a strictly increasing cutoff sequence such that no common refinement sends all separated plus pairs to zero in the iterated sense. The tests are fixed when taking limits. This allows varying signs and arbitrary behavior outside the chosen sequences.

* [Witness.lean](MagneticVacuum/Witness.lean) proves, under the A bounds, the P pointwise estimate and the identification of the plus field, that this is equivalent to a lower bound in modulus for one fixed separated pair on finite rectangles.
* [Rectangles.lean](MagneticVacuum/Rectangles.lean) requires arbitrarily late simultaneous hits for every finite prefix of the chosen periods. [Blocks.lean](MagneticVacuum/Blocks.lean) permits the period in a finite block to depend on the cutoff. [Obstruction.lean](MagneticVacuum/Obstruction.lean) checks why separate recurrence fails and how sparse successful periods suffice.
* [Average.lean](MagneticVacuum/Average.lean) supplies a finite weighted test on the original undivided readings. Weights can vary with the cutoff. The same weights multiply the corresponding vacuum integrals. In particular, an independently renormalized comparison measure is unnecessary.

## Construction and gap

[Existence.lean](MagneticVacuum/Existence.lean) proves the following results in `MagneticVacuum`. Each concludes [`LatticeGap.Existence`](../lattice_gap_statement_20261229/LatticeGap/Final.lean) before any invocation of the final gap implication. [Final.lean](MagneticVacuum/Final.lean) gives the four corresponding `final_of_*` results.

| Construction theorem | Mass | Scalar | Open estimates before and after | Data conditions before and after |
| --- | --- | --- | ---: | ---: |
| `existence_of_massless_seven` | zero | direct | 26 | 73 |
| `existence_of_massless_averaged_seven` | zero | averaged | 26 | 72 |
| `existence_of_open_seven` | small residual | direct | 27 | 69 |
| `existence_of_open_averaged_seven` | small residual | averaged | 27 | 68 |

The [programme records](MagneticVacuum/Inputs.lean) differ from [#2510](../overlap_periodic_tests_20261231) only in the replacement of `twistedPair` by `signal`. [Selection.lean](MagneticVacuum/Selection.lean) takes the ordinary limit on the same axes. [Chosen.lean](MagneticVacuum/Chosen.lean) and [Sector.lean](MagneticVacuum/Sector.lean) use the nonvanishing conclusion only at this limit. There is no assertion about the other limits, an unconditional interacting theory or a uniform gap across vacua. No scoring change is proposed.

[Proof and source references](PROOF.md) · [Verification record](RECEIPT.md) · [Verifier output](VERIFIED.txt) · [Axiom reports](axioms.json)

## Reproduction

Use Python 3.10 or later, Lean 4.19.0 on x86-64 Linux and the locked libraries of [the formal project](../mass_gap_formal_20261227) already built. Start in this directory. Set the variables to absolute paths, using a new output directory for each build. Reuse any verified input tree by skipping its build.

```sh
PACKET="$PWD"
cd ../overlap_fixed_words_20261231
python3 -I -B inputs.py
python3 -I -B upstream.py
python3 -I -B upstream.py --lean "$LEAN" --jobs 3 --out "$INPUTS"
python3 -I -B -u ../overlap_energy_selection_20261231/verify.py \
  --lean "$LEAN" --jobs 3 --objects "$INPUTS" --out "$ENERGY"
python3 -I -B -u ../overlap_charge_square_20261231/verify.py \
  --lean "$LEAN" --jobs 3 --objects "$INPUTS" --selection "$ENERGY" --out "$SQUARE"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 3 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --out "$WORDS"
python3 -I -B -u ../overlap_periodic_tests_20261231/verify.py \
  --lean "$LEAN" --jobs 3 --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" \
  --words "$WORDS" --out "$PERIODIC"
cd "$PACKET"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 3 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
```

The verifier stages the objects of the pinned inputs, compiles the new sources, checks the declarations separately and together, compares the hypotheses and replays the dependencies of all new theorems from an empty kernel.
