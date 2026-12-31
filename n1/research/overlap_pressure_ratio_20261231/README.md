# Selecting the original energy with a subextensive log comparison

[Group 1 claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8255659267) · [scope and progress](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8256080002) · adjoint overlap, #1686. Operator Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. Lean 4.19.0.

## What changes

[PressureRatio.choose_pressure](PressureRatio/Choice.lean) selects the **original** trajectory, with one coupling, one period subsequence and one common cutoff subsequence. At each selected period take the cutoff limit first. Then take the period limit. The energy tends to zero, the original compensated A vacuum has its required lower bound, and all prescribed countably many almost-everywhere tests hold at the chosen coupling.

The comparison between the original finite vacua in [Vacuum energy, Lemma 2](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md) can allow an unbounded ratio. Write $d=lK$, $a=\mathrm{lo}$, $C>0$, $a+4C\le\mathrm{hi}$, $J=[a+C,a+3C]$ and $V_i=L(id)^4$. Use $Z_A,Z_P$ at the same $(id,N,x)$, each with its prescribed geometry. One option with the original energy sign is the following test.

$$
\exists\eta>0,\ \forall\epsilon>0,\ \forall i\ \text{late},\
\forall N\ \text{late for }i,\qquad
\left|\{x\in J:Z_P\le e^{\epsilon V_i}Z_A\}\right|\ge\eta .
$$

Here the length bound is uniform in $\epsilon$. The set may vary with $\epsilon,i,N$. There is no choice of the final coupling in this test. See [of_area](PressureRatio/Inputs.lean) and the [equivalence for comparison](PressureRatio/Equivalence.lean).

## Joint estimate

[PressureFive](PressureRatio/Inputs.lean) asks for five estimates with a single existential witness $0<u_i\le1$. Set $\tau_i=-\log(u_i)/V_i$.

| Estimate | Required input |
| --- | --- |
| Size | The original disk holomorphy and size bounds |
| Comparison | $\tau_i\to0$ and a fixed positive lower bound on $\int_J Z_A/(Z_A+u_i Z_P)$ for late $i$, then late $N$ |
| Floor | The same [late magnetic point](../overlap_vacuum_share_20261231/VacuumShare/Finite.lean) |
| Matching | The same [real strip matching](../overlap_trial_shift_20261231/) for original couplings |
| Sign | At bounded A deficit, $-e\le\epsilon(1+u_i r)$ eventually on the open strip, for every original cutoff limit with ratio $r$ |

The [last sign estimate](PressureRatio/Fraction.lean) becomes more demanding for smaller $u_i$. Both changed estimates must hold for the **same** weights. The original sign implies the displayed one for any positive weights. [of_share](PressureRatio/Inputs.lean) gives the whole implication from [#2620](../overlap_vacuum_share_20261231/README.md) by setting $u_i=1$. The sublevel test alone is equivalent to the existence of weights for the comparison field. It does not imply the sign estimate.

[Two analytic models](PressureRatio/Sharp.lean) separate this comparison from fixed-weight visibility and rule out allowing even an arbitrarily small fixed positive cost per unit volume in general. These statements concern the analytic selection argument. No model here is asserted to be a family of interacting lattice vacua.

## Construction and gap

[Existence.lean](PressureRatio/Existence.lean) proves four conditional implications to `LatticeGap.Existence`. [Final.lean](PressureRatio/Final.lean) then invokes `LatticeGap.final_of_existence`. Counts below compare the input lists to #2620.

| Construction in `PressureRatio` | Mass | Open estimates | Additional data conditions |
| --- | --- | ---: | ---: |
| `existence_of_massless_pressure` | exact zero | 24 → 24 | 69 → 69 |
| `existence_of_massless_averaged_pressure` | exact zero | 24 → 24 | 68 → 68 |
| `existence_of_open_pressure` | small residual | 25 → 25 | 65 → 65 |
| `existence_of_open_averaged_pressure` | small residual | 25 → 25 | 64 → 64 |

The witness belongs to the estimates. It does not change the coupling family, original subtraction, data, mass conditions or downstream field and contact requirements. The physical comparison, sign and other estimates still need proofs on a common family. No unconditional existence, mass gap or score increase is claimed.

[Proof](PROOF.md) · [Verification](RECEIPT.md) · [Run](VERIFIED.txt) · [Axioms](axioms.json)

## Reproduction


Use Python 3.10 or newer, Linux x86-64 and the toolchain and Mathlib of the [formal project](../mass_gap_formal_20261227). Set absolute paths. Follow [the preceding packet](../overlap_vacuum_share_20261231/README.md#reproduction) through the verification of #2620. Name its verified output directory `$SHARE`, retain all its inputs including `$TRIAL` and `$MATCHING`, and use two new output directories here. Verified dependency trees can be reused.

```sh
PACKET="$PWD"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 4 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --share "$SHARE" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```

The last command checks the packet again in a fresh directory. It links only the external objects and compares source bytes, compiled objects and individual reports. Use the toolchain binary for `$LEAN`.
