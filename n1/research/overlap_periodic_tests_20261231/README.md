# Periodic tests for the adjoint overlap construction

[Group 7 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8249705434). Operator Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. Lean 4.19.0.

The magnetic functional in the construction only needs an eventual bound on **each fixed separated word**. It suffices to bound three real readings of the original P integral from above in units of the original P vacuum. The test profiles in this criterion are real, nonnegative and have integral one. The labels can be taken in a single countable spanning set.

## Exact input

In [Readings.lean](PeriodicTests/Readings.lean), `Pointwise X` is

```lean
∀ l : Word Label, SepP X.d (tests l) →
  ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖X.corr i N l‖ ≤ C
```

The P period is fixed. The A period index is `i`. The cutoff `N` goes to infinity first. The constant may depend on the word, the first threshold may depend on the word, and the second threshold may also depend on `i`. No common derivative order, modulus of continuity, or cutoff across tests is required in this input.

* [Criterion.lean](PeriodicTests/Criterion.lean) gives `generator_test` and `countable_test`. With the retained `TwistedPair`, the [three inequalities](PeriodicTests/Numerator.lean) for every separated list of probability profiles are equivalent to `Pointwise`. Countability applies only to labels. A test from each member of a countable dense set would require a separate argument.
* [Bound.lean](PeriodicTests/Bound.lean) proves `Pointwise X ↔ LatticeDag.Xi.PeriodicBound X`. The cutoff in the latter estimate may depend on the tests. The previous `PeriodicEstimate` implies the new input. We do not recover its uniform cutoff.
* [Selection.lean](PeriodicTests/Selection.lean) and [Shift.lean](PeriodicTests/Shift.lean) use different estimates for the two limits. Translation of a test by a varying mesh displacement uses the finite-cutoff estimate at a fixed period.

## Construction and gap

[Existence.lean](PeriodicTests/Existence.lean) proves the following results in `PeriodicTests`. Each concludes [`LatticeGap.Existence`](../lattice_gap_statement_20261229/LatticeGap/Final.lean) before any invocation of the final gap implication. [Final.lean](PeriodicTests/Final.lean) gives the four corresponding `final_of_*` results.

| Construction theorem | Mass | Scalar | Open estimates before and after | Data conditions before and after |
| --- | --- | --- | ---: | ---: |
| `existence_of_massless_seven` | zero | direct | 26 | 73 |
| `existence_of_massless_averaged_seven` | zero | averaged | 26 | 72 |
| `existence_of_open_seven` | small residual | direct | 27 | 69 |
| `existence_of_open_averaged_seven` | small residual | averaged | 27 | 68 |

Of the [inputs](PeriodicTests/Inputs.lean) compared with [#2463](../overlap_fixed_words_20261231), only `periodicEstimate` changes type. In particular the physical upper bounds, the twisted-pair estimate, the null identities and the comparison of expansions remain to be supplied. There is no claim of an unconditional construction, a uniform gap across vacua or a change of score.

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
cd "$PACKET"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 3 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
```

The verifier stages the objects of the pinned inputs, compiles the new sources, checks the declarations separately and together, compares the hypotheses and replays the dependencies of all new theorems from an empty kernel.
