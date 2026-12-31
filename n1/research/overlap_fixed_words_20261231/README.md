# Adjoint overlap construction from estimates on each fixed word

[Group 1 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8248215901). Operator Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. Lean 4.19.0.

The lattice construction can dispense with `FilledCellsO` as an independent estimate. The argument also allows the number of derivatives in the zero-mass contact estimate to depend on the length bound. The proof constructs the limit **before** invoking the mass gap theorem.

## Entry points

[Existence.lean](FixedWords/Existence.lean) gives four theorems with conclusion [`LatticeGap.Existence`](../lattice_gap_statement_20261229/LatticeGap/Final.lean). They produce a trajectory, a renormalization and a measure on vacua satisfying `IsLatticeLimit` and almost surely `SYM` and `NoNumber`. [Final.lean](FixedWords/Final.lean) applies `LatticeGap.final_of_existence` separately to each result.

| Theorem in `FixedWords` | Mass | Scalar input | Open estimates in #2422 | Here | Data conditions in both |
| --- | --- | --- | ---: | ---: | ---: |
| `existence_of_massless_seven` | exactly zero | direct | 27 | **26** | 73 |
| `existence_of_massless_averaged_seven` | exactly zero | average | 27 | **26** | 72 |
| `existence_of_open_seven` | small residual | direct | 28 | **27** | 69 |
| `existence_of_open_averaged_seven` | small residual | average | 28 | **27** | 68 |

The corresponding names for the final implication start with `final_of_`. The [inputs](FixedWords/Inputs.lean) retain the seven estimates of [#2368](../overlap_energy_selection_20261231), the [charge-square reduction of #2414](../overlap_charge_square_20261231) and eighteen common programme estimates. At zero mass the one extra estimate is `contactZero`. With a small residual mass there are two, `massComparison` and `contact`. Both routes use `Ordered.ContactIsLowerN` at zero mass. The positive-mass contact clause already had this form. The counts do not use the alternative presentations of the data in #2334 and #2340.

## Why the cutoff may depend on the word

1. [Each filling](FixedWords/Filling.lean) costs at most a constant to the power of the number of cells. The constant is uniform. The cutoff may depend on the entire word. The [one-cell](FixedWords/Chess.lean) and [two-cell](FixedWords/Two.lean) arguments pass to a single ultrafilter at fixed period. Each fixed test has its own eventual bound along that filter.
2. [Two estimates](FixedWords/Windows.lean) replace one uniform estimate. For the cutoff limit the seminorm is fixed across periods. At finite cutoff the bound for all tests uses a seminorm obtained by Baire at the given period. The [diagonal extraction](FixedWords/Limits.lean) and [mesh translations](FixedWords/Mesh.lean) keep those orders separate.
3. [The same programme](FixedWords/Programme.lean) gives the point functions, reflection and translation laws, flux, charges and magnetic readings used in the construction. The charge square can still be proved [using just the rotation comparison](FixedWords/Stage.lean) from the short-distance frame.

[Proof and provenance](PROOF.md) · [Verification record](RECEIPT.md) · [Verifier output](VERIFIED.txt) · [Axiom reports](axioms.json)

The result eliminates a logical dependency. It does not give the previous filled-grid bound with a cutoff uniform over all words. In particular, the physical estimates `ManyFieldsO`, `ReflectionPositiveO` and the length-dependent contacts remain hypotheses. Neither the existence of data satisfying the remaining hypotheses nor a positive uniform gap over the vacua has been proved here. There is no proposed change of score.

## Reproduction

Use Python 3.10 or later, Lean 4.19.0 on x86-64 Linux and the locked libraries of [the formal project](../mass_gap_formal_20261227) already built. Run in this directory with absolute paths. Each output directory must be new.

```sh
python3 -I -B inputs.py
python3 -I -B upstream.py
python3 -I -B upstream.py --lean "$LEAN" --jobs 3 --out "$INPUTS"
python3 -I -B -u ../overlap_energy_selection_20261231/verify.py \
  --lean "$LEAN" --jobs 3 --objects "$INPUTS" --out "$ENERGY"
python3 -I -B -u ../overlap_charge_square_20261231/verify.py \
  --lean "$LEAN" --jobs 3 --objects "$INPUTS" --selection "$ENERGY" --out "$SQUARE"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 3 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --out "$RUN"
```

The first two commands audit repository sources and imports. The next three build the inputs. Skip any input build with a verified tree already available. The last command verifies the 3,065-source lock and both auxiliary manifests, stages only their objects, compiles the packet, runs joint checks, compares the complete consumers and replays the proof dependencies from an empty kernel. For an explicit comparison with this run, use `sha256sum -c "$PACKET/MODULES.sha256"` inside `$RUN`, with `$PACKET` the absolute path to this directory.
