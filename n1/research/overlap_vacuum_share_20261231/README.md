# Energy selection from an integrated vacuum share

[Group 1 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8254653986) · [scope](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8254755356) · adjoint overlap. Operator Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. Lean 4.19.0.

## Result

[choose_visible](VacuumShare/Choice.lean) selects one real coupling, one increasing period sequence and one common increasing cutoff sequence for the **original** vacuum ratio, energy, subtraction and any prescribed countable list of almost-everywhere tests. The cutoff limit is taken first, separately at each selected period. The energy goes to zero in the subsequent period limit.

The main change concerns the comparison in [Vacuum energy, Lemma 2](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md). Put $d=lK$, $a=\mathrm{lo}$, $C>0$, $a+4C\le\mathrm{hi}$ and $J=[a+C,a+3C]$. Let $Z_A,Z_P$ be the original finite real vacua at $(id,N,x)$ with their original geometries. Use the same coupling family throughout. [Visible](VacuumShare/Finite.lean) asks for

$$
\exists\eta>0,\quad\forall i\text{ sufficiently large},\quad
\forall N\text{ sufficiently large for }i,\qquad
\int_J\frac{Z_A}{Z_A+Z_P}\,dx\ \ge\ \eta .
$$

The quotient is bounded by one. The common scalar subtraction cancels inside it. There is no pointwise ordering of the two vacua in this test. A lower bound on the measure where $Z_P\le B Z_A$ for some fixed $B$ suffices. The argument in [PROOF.md](PROOF.md) also shows why the additive comparison in the old input implies this test even when neither compensated vacuum has a uniform lower bound throughout the window.

## Inputs

[ShareFive](VacuumShare/Inputs.lean) has five estimates. [The comparison](VacuumShare/Inputs.lean) takes all five from [#2591](../overlap_trial_shift_20261231/README.md), using only the original lattice and width assumptions.

| Previous estimate | Estimate used here |
| --- | --- |
| Disk size and holomorphy | Unchanged |
| Pointwise additive twist comparison | Integrated A share above |
| One compensated magnetic lower bound for every retained period | [LateFloor](VacuumShare/Finite.lean) only for late retained periods |
| Matching along the progression on the left strip | Unchanged |
| Uniform asymptotic sign at bounded deficit | [WeightedSign](VacuumShare/Sign.lean) on the strip at retained periods, with $-e\le\epsilon(1+r)$ for the original limiting ratio $r$ |

The change of normalization in [Separation](VacuumShare/Separation.lean) rules out recovering the old point floor in general, conditional on inhabitation of the new data. The two [analytic examples](VacuumShare/Boundary.lean) concern abstract analytic rows. They distinguish the share test from pointwise comparison and show why a condition on the relative size matters even with joint floors and a favorable energy sign.

## Construction and gap

The [construction theorems](VacuumShare/Existence.lean) conclude `LatticeGap.Existence`. [The final implications](VacuumShare/Final.lean) then apply the original `LatticeGap.final_of_existence`. The changes below compare the theorem inputs with #2591. These are counts of fields in those interfaces.

| Construction in `VacuumShare` | Mass | Open estimates | Additional data conditions |
| --- | --- | ---: | ---: |
| `existence_of_massless_share` | exact zero | 24 → 24 | 69 → 69 |
| `existence_of_massless_averaged_share` | exact zero | 24 → 24 | 68 → 68 |
| `existence_of_open_share` | small residual | 25 → 25 | 65 → 65 |
| `existence_of_open_averaged_share` | small residual | 25 → 25 | 64 → 64 |

The open programme, field data, lists, thinnings, mass and contact conditions are unchanged. The five estimates still have to be proved on the physical trajectory. In particular this work does not supply the actual interacting share or sign estimate. No score change or unconditional gap is claimed.

[Proof](PROOF.md) · [Verification](RECEIPT.md) · [Run](VERIFIED.txt) · [Axioms](axioms.json)

## Reproduction

Use Python 3.10 or newer, Linux x86-64 and the toolchain and Mathlib of the [formal project](../mass_gap_formal_20261227). Set absolute paths. Follow [the preceding packet](../overlap_trial_shift_20261231/README.md#reproduction) through the verification of #2591. Name its verified output directory `$MATCHING`, retain all its inputs including `$TRIAL`, and use two new output directories here. Verified dependency trees can be reused.

```sh
PACKET="$PWD"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 4 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```

The last command checks the packet again in a fresh directory. It links only the external objects and compares source bytes, compiled objects and individual reports. Use the toolchain binary for `$LEAN`.
