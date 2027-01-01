# A signed pressure test on the original finite lattices

The five estimates of [PressureRatio](../overlap_pressure_ratio_20261231/README.md) already force the **negative part** of the log pressure difference to vanish in $L^1$ in the ordered limit. The proof precedes the choice of a coupling or an energy. This resolves the cancellation issue in replacing a sequence of sublevel estimates by a single signed integral. The upper estimate on that integral is a separate physical requirement.

## Statements

Keep the lattices, disk, matching step $d=lK>0$, $C>0$ and $x_0+4C\le F.\mathrm{hi}$ of [#2847](../overlap_pressure_window_20270101/README.md), with $x_0=F.\mathrm{lo}$. Write $V_i=L(id)^4$, $J=[x_0+C,x_0+3C]$ and

$$
 g_{i,N}(x)=\frac{1}{V_i}\log\frac{Z_P(x,id,N)}{Z_A(x,id,N)}.
$$

Both entries are the original massless [partition functions](../lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean). They share one scalar subtraction, which cancels [exactly](SignedPressure/Finite.lean). All assertions of the form $f\le_{\rm ord}0$ below mean that for **every** $\epsilon>0$, for all sufficiently large $i$ and then all sufficiently large $N$ depending on $i$, one has $f_{i,N}\le\epsilon$. This is a one-sided limit bound.

* [`from_five`](SignedPressure/Negative.lean) proves $\int_J(-g_{i,N})_+\le_{\rm ord}0$ under `PressureFive`, with the original positive floor on the weighted fraction. In particular this part does not use a full-area hypothesis.
* Retain the disk bound `PartitionSize`, the P lower witness `LateFloor`, the bare coupling match `Narrow` and the original sign `EnergyNonneg`. Then [`mean_iff` and `absolute_iff`](SignedPressure/Test.lean) give

$$
 \text{FullPressure}
 \quad\Longleftrightarrow\quad
 \int_J g_{i,N}\le_{\rm ord}0
 \quad\Longleftrightarrow\quad
 \int_J |g_{i,N}|\le_{\rm ord}0 .
$$

There is also a version with a relaxed sign test. For each deficit budget $B$ and $\epsilon>0$ ask for **some** $\sigma>0$ and all sufficiently large $i$ such that
$$
 -e\le\epsilon\big(1+\exp(-\sigma V_i)r\big)
$$
for all $x\in(x_0,x_0+4C)$ and every original cutoff limit there with $H\le B$. See [`Sign`](SignedPressure/Sign.lean). It follows from `EnergyNonneg`. For fixed $B,\epsilon$ use the weight $\exp(-\min(\sigma,\epsilon)V_i)$ for both the sign and the sublevel set. The five fields of [`Source`](SignedPressure/Source.lean) are size, the signed upper estimate, the magnetic lower witness, matching and this sign test. Under the lattice and width hypotheses,

$$
 \text{Source} \quad\Longleftrightarrow\quad
 \text{FullPressure}\ \wedge\ \text{Sign}.
$$

The sign on the right is retained. The implication from `FullPressure` alone to the signed upper estimate uses no extra sign assumption. The original twist and sign estimates together with size, lower witness and matching suffice for `Source` by `source_of_original`.

## Proof before selection

**Obtaining a common point.** Write $H_P=-\log|F_P|/V_i$ and $H_A=-\log|F_A|/V_i$ for the compensated functions. Then $g=H_A-H_P$. Each deficit is at least $-U$ by the disk bound. The [P moment](../overlap_vacuum_share_20261231/VacuumShare/Expense.lean) gives $\theta>0$ and $\int_J\exp(\theta H_P)\le M$. Even $\int_J g\le1$ therefore gives a point of $J$ with

$$
 \theta(H_A+H_P)\le \theta g+2\exp(\theta H_P)
 \le (\theta+2M)/|J|.
$$

Both deficits are bounded above at this same point. This is [`ticket_mean`](SignedPressure/Ticket.lean). In the proof starting from `PressureFive` use [`prepare`](../overlap_pressure_ratio_20261231/PressureRatio/Pair.lean) instead. No argument estimating the negative part is used to find the common point.

**Moving the endpoint to a prescribed point.** Work first on the completed rows with the clipped potential $v$ of [PressureRatio](../overlap_pressure_ratio_20261231/PROOF.md). Fix any bound $R\ge0$ on the guard $G$. At history length $n$ take $W_n$ to be the endpoint threshold **plus** $R$. The average of the accumulated guard on the last strip gives $y$ to the right of $J$ with depth at most $2^{-n}W_n+\delta$. For each $x\in J$ with $G(x)\le R$ the [clipped integral inequality](SignedPressure/Horizon.lean) gives
$$
 0\le \int_x^y \mathrm{clip}(\mathrm{speed})\le v(y)-v(x)+\delta .
$$
Consequently $v(x)\le 2^{-n}W_n+2\delta$. The threshold grows at most linearly in $n$. First choose $R$ by the uniform integral bound on $G$, then $n$ and the error, and finally take late indices. [`depth_area`](SignedPressure/Depth.lean) and [`panel_area`](SignedPressure/Panel.lean) give small depth outside a set of arbitrarily small length. This calculation uses the negative clipped estimate before selection.

**Returning to the raw ratio.** With $q=P/A$, $z=tq/(1+tq)\le q$ and auxiliary offset $a$, the depth satisfies $Vv=\log(1+z+a)-\log(z+a)$. Once $\log 2\le\epsilon V/2$, and at that fixed period $a\le e^{-\epsilon V}$, $v\le\epsilon/2$ implies $q\ge e^{-\epsilon V}$ by [`unpad`](SignedPressure/Padding.lean). [Restoring both translated indices](SignedPressure/Restore.lean) gives $-g\le\epsilon$ on sets of length tending to $|J|$. No rate in the cutoff is assumed.

**Paying for the complement.** For $y\le U+H_P$ and any $\delta>0$, the [tangent estimate](SignedPressure/Charge.lean) gives
$$
 y_+\le |U-\theta^{-1}\log(\theta\delta)|+\delta\exp(\theta H_P).
$$
Use $y=-g$. For a good set with error and missing length at most $\rho$, its integral and that of the complement sum to at most $\rho(|J|+|U-\theta^{-1}\log(\theta\delta)|)+\delta M$. Choose $\delta$ before $\rho$. This proves the [one-sided integral bound](SignedPressure/MeanBound.lean). Now [`mean_absolute`](SignedPressure/Balance.lean) uses $|g|=g+2(-g)_+$. [Chebyshev's inequality](SignedPressure/Positive.lean) gives the required sublevels.

**Converse.** A full floor gives the same common point through the original positive comparison. This time [use the A moment](SignedPressure/Electric.lean) and $g\le U+H_A$. The [unweighted full area](../overlap_pressure_window_20270101/README.md) controls the good part for $g$, giving [`mean_of_full`](SignedPressure/Reverse.lean). In particular the two directions use different moments.

## Conditional construction

| Branch | Ordered limit and witnesses | Gap application |
| --- | --- | --- |
| Zero, direct | [`interval_of_massless_stages`](SignedPressure/Massless.lean) | `finalAE_of_massless_stages` |
| Zero, averaged | [`interval_of_massless_averaged_stages`](SignedPressure/MasslessAverage.lean) | `finalAE_of_massless_averaged_stages` |
| Residual, direct | [`interval_of_open_stages`](SignedPressure/Open.lean) | `finalAE_of_open_stages` |
| Residual, averaged | [`interval_of_open_averaged_stages`](SignedPressure/OpenAverage.lean) | `finalAE_of_open_averaged_stages` |

The table uses the namespace `SignedPressure`. The only change to the four input lists of [#2847](../overlap_pressure_window_20270101/README.md) is the substitution of `Source` for `FullPressure`. The family and the other physical inputs, including the signal and the field estimates, must still be supplied. No input is obtained from the almost-everywhere conclusion. See the [receipt](RECEIPT.md) for the separate dependency checks, and the [discussion of the two signs](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8275845405) with Hope7Happiness.

Adjoint overlap, Group 6 of [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8275822988), #305 E15.2. Operator Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra. No change to the shared lists or scores.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2847 instructions](../overlap_pressure_window_20270101/README.md#reproduction) and keep all the absolute input directories. Set `$INTERVAL` to its verified PressureWindow output directory. Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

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
  --twist "$TWIST" --weight "$WEIGHT" --columns "$COLUMNS" --readings "$READINGS" --flow "$FLOW" \
  --visible "$VISIBLE" \
  --native "$NATIVE" \
  --bounds "$BOUNDS" \
  --delay "$DELAY" \
  --windows "$WINDOWS" --index-root "$INDEX_ROOT" \
  --stages "$STAGES" \
  --vacua "$VACUA" \
  --interval "$INTERVAL" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
