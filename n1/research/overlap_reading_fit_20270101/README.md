# The spinor readings and the common fit

For the box column and the smooth comparison, the first derivative of the occupied projection is $i\Gamma\gamma_\mu/(2M\theta_M)$. A single spinor test therefore mixes the two chiralities. Keeping the lower readings removes the ambiguity. In particular the full matching problem and the problem with the undifferentiated top block removed both have a unique solution on normalized columns.

The size of the error from dropping constants can be measured on a **finite, gauge-invariant two-slot stencil**. For any $d\ge1$ one stencil at each width annihilates all the flat spinor tests of positive total order at most $d$. After a quarter turn its reading on a specified pair of orders $(1,0)$ is $(1+1/M)/2$ for the box and $1$ for the smooth comparison. The omitted pair of constants reads $1$. The example works on a local lattice cube with arbitrary SU(2) links. The spinor readings are taken at identity. [Construction and limitations](STENCIL.md).

## Lean interface

Import `ReadingFit.Coordinates` on Lean 4.19.0. The [proof](PROOF.md) follows [Charge, Lemmas 2 and 4](../overlap_adjoint_20261205/overlap_schedule_charge_equivariance_dec27.md#L56-L124) and [Short distance (8)](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md#L165-L190).

| Input | Result |
| --- | --- |
| Either transfer and any positive integer width | [`physical_punctured`, `physical_smooth`, `physical_first` and `physical_onto`](ReadingFit/Measured.lean) use the actual free alias sum and donor gamma matrices. |
| Any symbol with the prescribed origin value | [`AtOrigin.rotate_list` and `AtOrigin.top`](ReadingFit/Turn.lean) give joint kernel invariance and the leading character. |
| A normalized family on a full or reduced list | [`OnMenu.system`](ReadingFit/Blocks.lean) and [`OnMenu.unique`](ReadingFit/Fit.lean) solve all profile orders. [`Tests.same_fit`](ReadingFit/Coincide.lean) compares fits with the same columns by inclusion of the bare samples. |
| Incoming averages respecting the turn and invertible computed diagonal blocks | [`Tests.construct`](ReadingFit/Induction.lean) builds the columns. [`Tests.expand`, `Tests.matrices` and `Tests.common`](ReadingFit/Equation.lean) prove the equation, the two matrix identities and consistency in the eligible order. [`Tests.success`](ReadingFit/Prices.lean) suffices for invertibility. |
| The projected Wick start of [#2825](../overlap_column_twist_20270101/), a compatible linear transfer and the full matching equations | [`Tests.eight`](ReadingFit/Short.lean) proves the coefficient identity for any solution. The submitted coefficients need not even be assumed linear. |
| All ordered spinor coordinates and the bare exact-weight columns | [`true_fit`](ReadingFit/Coordinates.lean) identifies every fitted coordinate with the unprojected moment for both transfers. |

## What is still needed

The complete spinor example imposes no colour or curvature constraints. For the physical space, [`Tests`](ReadingFit/Tests.lean) requires separating coordinates, the formula of Fields (3) for those coordinates and the two elementary spin actions on bare samples and on target coefficients. One must still realize these data and the incoming transfers on the actual shared histories, prove the uniform estimates there, and identify the ordered inverse transport and the fitted map with the chosen `o.R0`. No commutation property of an individual projected reading is an input. No step assumes `ChargeTwo`, `charge_at` or a root theorem.

The [index root](../lattice_gap_index_root_20270101/) still needs its turn condition on the same map. The package removes no estimate or data condition and requests no score change.

[Group 6 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8271645293), route adjoint overlap [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), E15.2. Operator Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra. [Verification record](RECEIPT.md) and [replay log](VERIFIED.txt).

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2825 instructions](../overlap_column_twist_20270101/README.md#reproduction) and keep all the absolute input directories. Set `$COLUMNS` to its first verified output directory. Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

```sh
PACKET="$PWD"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 3 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --share "$SHARE" \
  --pressure "$PRESSURE" --running "$RUNNING" --wave "$WAVE" --scalar "$SCALAR" \
  --trace "$TRACE" --axial "$AXIAL" --alignment "$ALIGNMENT" \
  --frame "$FRAME" --symmetry "$SYMMETRY" \
  --character "$CHARACTER" --finite "$FINITE" \
  --index "$INDEX" --spin "$SPIN" --comparison "$COMPARISON" --split "$SPLIT" --affine "$AFFINE" --four "$FOUR" --links "$LINKS" \
  --twist "$TWIST" --weight "$WEIGHT" --columns "$COLUMNS" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
