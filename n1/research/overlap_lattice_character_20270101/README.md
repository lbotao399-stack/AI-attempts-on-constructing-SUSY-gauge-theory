# One ordered charge-two test for the lattice character

The [programme theorem](LatticeCharacter/Programme.lean) replaces the character for every reconstruction with **one family of scalar limits on the original lattice**. It uses the same trajectory, coefficients, means, names and selections. It applies both to the exact-zero programme and to the programme with a small residual mass.

## What to estimate

For each slot choose a generator of `D.G` and project it onto any one of the four eigenvalues of [the quarter turn](LatticeCharacter/Labels.lean). Keep the given order. The [test](LatticeCharacter/Test.lean) asks for vanishing in the original `Tiny` sense only when

* there are at least two slots, with compact tests of pairwise disjoint support, and
* the chosen eigenvalues multiply to $-1$.

Use the ordered, mean-subtracted zero-mass readings of `o.R0`. Test each fixed word along every original selection. There is no sum over a basis, supremum over tests or choice of a new limit. The empty word and all one-point tests are omitted. The Fourier projections need no closure property of the generator list.

[The comparison](LatticeCharacter/Ordered.lean) uses the existing zero-mass contact and many-field estimates. The [proof](PROOF.md) explains how the field algebra and spacetime symmetry supply the other character clauses, including the rotations and the mirror current. In particular, no exact dimension bound on the **raw** current name is added.

## Scope of the equivalence

[The forward proof](LatticeCharacter/Selected.lean) gives the same explicit `lQuarter` for every reconstruction. [The converse](LatticeCharacter/Equivalent.lean) proves, under the same data conditions, that the new record is equivalent to the previous record together with **one** realization carrying that specified character. [Existence of the family](LatticeCharacter/Realizations.lean) rules out vacuity. A previous proof using unrelated existential characters need not supply this specific one.

| Route | [Construction](LatticeCharacter/Existence.lean) | [Gap](LatticeCharacter/Final.lean) | Estimate fields | Other data conditions |
| --- | --- | --- | ---: | ---: |
| Exact zero | `existence_of_massless_character` | `final_of_massless_character` | 24 | 69 |
| Exact zero, averaged | `existence_of_massless_averaged_character` | `final_of_massless_averaged_character` | 24 | 68 |
| Small residual | `existence_of_open_character` | `final_of_open_character` | 25 | 65 |
| Small residual, averaged | `existence_of_open_averaged_character` | `final_of_open_averaged_character` | 25 | 64 |

Only `latticeCharge` changes to `chargeTwo`. The counts stay fixed. The ordered charge-two estimates for the interacting fields remain open. One must still supply the actual contact and other estimates, including the frame, energy growth and magnetic signal. No index divisibility, unconditional field construction, unconditional gap or score change is claimed.

## Provenance

[Group 6 of issue #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8264511623), adjoint overlap, issue #305. Operator Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra.

* [Li Botao's archived raw adapter](../native_referee_source_packet121_20261230/OriginalLatticeChargeRawAdapter.UNREPLAYED.lean), commit `fa7ded214`, is the source of [Raw](LatticeCharacter/Raw.lean) and [Labels](LatticeCharacter/Labels.lean), with corrections for the phase calculation and the submodule inclusion. [The source note](../native_referee_source_packet120_20261230/PR2133-actual-original-LatticeCharge-raw-contact-reentry-and-common-label-quarter-character-dec30.md) identifies the distinction between the occupied insertion and the raw polynomial.
* [The original descent](../lattice_gap_dag_20261229/LatticeDag/Split/Ring/Neutral.lean) supplies the first part of [Descend](LatticeCharacter/Descend.lean). [The order of limiting operations](../lattice_gap_dag_20261229/LatticeDag/Xi.lean) is unchanged. [FrameRotations](../overlap_frame_rotations_20270101/) supplies the preceding records and construction consumers. The existence argument also uses [FixedWords](../overlap_fixed_words_20261231/).
* [Verification](RECEIPT.md) gives the input locks, field comparisons, proof dependencies, joint replay and independent repeat.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2771 instructions](../overlap_frame_rotations_20270101/README.md#reproduction), retain all paths including `$ALIGNMENT` and assign the verified output to `$FRAME`. Use absolute paths and two new output directories. Run from this directory.

```sh
PACKET="$PWD"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 3 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --share "$SHARE" \
  --pressure "$PRESSURE" --running "$RUNNING" --wave "$WAVE" --scalar "$SCALAR" \
  --trace "$TRACE" --axial "$AXIAL" --alignment "$ALIGNMENT" \
  --frame "$FRAME" --symmetry "$SYMMETRY" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```

The last command checks the packet again in a fresh directory. It links only the external objects and compares source bytes, compiled objects and individual reports. Use the toolchain binary for `$LEAN`.
