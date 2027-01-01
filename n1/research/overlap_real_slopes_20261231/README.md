# Selection of the vacuum from real coupling slopes

[Group 1 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8252654094) · [order of selection and scope of the rate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8252769198). Adjoint overlap. Operator Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. Lean 4.19.0.

## What changes in the construction

The input [Five](RealSlopes/Five.lean) retains the twist comparison, the point lower bound per retained period, the real coupling shift and the energy sign at bounded deficit of [#2545](../overlap_first_period_20261231/FirstPeriod/Six.lean). The fifth estimate is the original $\mathrm{PartitionSize}$. **Both normalized functions $F,F_P$ must be holomorphic on the disk with a common volume bound.** This is stronger than the bound alone. The earlier theorem obtained this regularity from an extension of the bare coupling and the common scalar. The implication $(\mathrm{Formulas},\mathrm{Six}) \Rightarrow \mathrm{Five}$ is proved by `of_six`.

The new [choice](RealSlopes/Choice.lean) and [existence](RealSlopes/Existence.lean) theorems require no complex coupling derivative estimate, no complex scalar $W$ and no identification of either normalized function away from the real window with a composition of the microscopic partition and that scalar. The real formulas and the original common subtraction $w$ remain in force. The original family's two-sided real secant bound holds **over the entire real window at every period and cutoff**, with two uniform constants. A derivative at the final coupling would not suffice for this proof.

* [Selection](RealSlopes/Common.lean) first obtains one sequence of periods and a full-measure set of couplings. At the chosen coupling it thins the common cutoff sequence once for all periods. [Choice](RealSlopes/Choice.lean) intersects the full-measure set with all countably many prescribed tests and uses one final period subsequence for the deficit bound. All readings refer to that same coupling and those same subsequences.
* [Strict midpoint inequality](RealSlopes/Convex.lean) holds for the original finite magnetic vacuum, every allowed geometry, every real bare coupling and every positive step. It gives [a separation of the inputs](RealSlopes/Separation.lean) even when the two normalized functions, all real couplings and the real scalar are held fixed.
* [Five from a first-period test](RealSlopes/Five.lean) retains the optional scalar-shift argument of #2545.

## Counts at the four entry points

The verification compares the types with the corresponding [construction](../overlap_first_period_20261231/FirstPeriod/Existence.lean) and [final implication](../overlap_first_period_20261231/FirstPeriod/Final.lean) of #2545. The four removed data conditions are precisely the projections of `Formulas`. No other downstream input is changed.

| Construction in RealSlopes | Mass | Open estimates | Conditions inside the data |
| --- | --- | ---: | ---: |
| `existence_of_massless_five` | zero | 25 → 24 | 73 → 69 |
| `existence_of_massless_averaged_five` | zero | 25 → 24 | 72 → 68 |
| `existence_of_open_five` | small residual | 26 → 25 | 69 → 65 |
| `existence_of_open_averaged_five` | small residual | 26 → 25 | 68 → 64 |

[The four final implications](RealSlopes/Final.lean) apply `LatticeGap.final_of_existence` to these constructions. The remaining inputs include the normalized analytic estimates, real shift, twist, point floor, limiting sign, physical field data and programme bounds. The theorem does not construct an interacting family or prove an unconditional gap. No change of score.

[Proof and sources](PROOF.md) · [Verification](RECEIPT.md) · [Run](VERIFIED.txt) · [Axioms](axioms.json)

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
python3 -I -B -u ../overlap_magnetic_vacuum_20261231/verify.py \
  --lean "$LEAN" --jobs 3 --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" \
  --words "$WORDS" --periodic "$PERIODIC" --out "$MAGNETIC"
python3 -I -B -u ../overlap_first_period_20261231/verify.py \
  --lean "$LEAN" --jobs 4 --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" \
  --words "$WORDS" --periodic "$PERIODIC" --magnetic "$MAGNETIC" --out "$FIRST"
cd "$PACKET"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 4 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
```

The verifier stages the objects of the pinned inputs, compiles the new sources, checks the declarations separately and together, compares the hypotheses and replays the dependencies of all new theorems from an empty kernel.
