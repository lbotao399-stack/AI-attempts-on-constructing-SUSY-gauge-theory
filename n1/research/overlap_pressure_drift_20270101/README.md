# From a positive area to almost every coupling

The original two finite trial readings force a strictly positive shift of the matched coupling. This allows a small upper pressure reading to move left across the window in **801 returns**. Together with the original sign of the energy it converts the fixed positive area test of [PressureRatio](../overlap_pressure_ratio_20261231/README.md) into the full area test of [PressureWindow](../overlap_pressure_window_20270101/README.md). One can then select the original almost-everywhere conclusion. The calculation starts before any selection of a coupling, energy or subsequence.

## Exact statement

Let $a=F.\mathrm{lo}$, $C>0$, $a+4C\le F.\mathrm{hi}$, $d=lK>0$ with the lattices of [Vacuum energy](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md), in particular (15) and (16). On $J=[a+C,a+3C]$ consider the original massless finite functions

$$
 V_i=L(id)^4,\qquad g_{i,N}(x)=V_i^{-1}\log\frac{Z_P(x,id,N)}{Z_A(x,id,N)} .
$$

Keep the common compensating scalar. It cancels in this ratio. In every ordered assertion below, take $i$ sufficiently large, then $N$ sufficiently large depending on $i$. In particular there is no common cutoff threshold over a tail of periods.

* **Area.** Assume there is one $\eta>0$ such that for each $\epsilon>0$, eventually in this order there is a measurable $E\subset J$ of length at least $\eta$ with $g_{i,N}\le\epsilon$ on $E$. The set can change with all these parameters.
* **Analytic and physical inputs.** Keep the disk, `PartitionSize`, the magnetic witness `LateFloor` and `EnergyNonneg` of the original family. The sign concerns the limits of the energy under a bounded deficit. We never assume a finite-cutoff sign or monotonicity of the finite ratio.
* **Matching.** Fix $0<\alpha\le C$. Eventually in the same order, for every $x\in[a+C,a+3C+\alpha]$, require the bare value at $((i+1)d,N,x)$ to equal the one at $(id,N+K,y)$ for some $y\in[x-C,x-\alpha]$. This is [`Displaced`](PressureDrift/Motion.lean). The usual `Narrow` alone allows $y=x$.

[**`counted` and `area_all`**](PressureDrift/Count.lean) give the area assertion for **each** $b<2C$ in place of $\eta$. For any fixed $0<\tau<\alpha$ the finite induction needs only $n\tau\ge 2C$. With the extra displacement and the sign, [`same_test`](PressureDrift/Whole.lean) gives `FullPressure ↔ PressureFive`. With the actual [`ReadPair`](../overlap_trial_shift_20261231/) of two trials on $[a,a+4C]$, [`trial_full` and `trial_absolute`](PressureDrift/Whole.lean) need just the area and analytic/physical inputs above. They conclude `FullPressure` and ordered $L^1$ convergence of $g$ to zero respectively.

## Proof

**1. From the trials to displacement.** [`from_trials`](PressureDrift/Motion.lean) uses the same two raw readings and the same error budget as `TrialShift.of_pair`. They give both `Narrow` and `Displaced` with $\alpha=C/400$. Indeed take the match from `of_pair`. If $y>x-C/400$, then

$$
 |x-(a+5C/2)|\le3C/2,\qquad |y-(a+2C)|\le C+C/400.
$$

Substituting the two estimates with coefficient $399$ and the common bare value in the original budget gives a contradiction, including at the closed endpoints. See [`inside_shift`](PressureDrift/Slack.lean). For **the two affine prediction bounds and budget alone**, the constant cannot be increased. [`edge`](PressureDrift/Edge.lean) takes $a=0,C=400$, intercepts $78400/399,0$, slopes $398/399,400/399$ about $1000,800$, with zero additive errors. The match of $x=400$ is uniquely $y=399$. This only tests the information content of the affine inequalities. It supplies no example of a physical gauge ensemble.

**2. A one-sided bound between two affordable points.** The area hypothesis gives an old comparison scale. [`PressureRatio.prepare`](../overlap_pressure_ratio_20261231/) applies with the magnetic witness. We build [one continuous nonnegative function $G$](PressureDrift/Create.lean) for both compensations. It has integral at most $M$ on the full interval $I=[a,F.\mathrm{hi}]$ and the same budget under the allowed stretches. It also bounds both normalized logarithmic deficits. In particular $G(x)\le T$ gives the two lower bounds $\exp(-V_iT)$ on the moduli of the compensated functions.

Write $v$ for the derivative of $-g$. A [secant](PressureDrift/Rate.lean) calculation makes $v$ the finite energy times a factor bounded above and away from zero. It does not require differentiating the bare coupling. At fixed $i$ and $T$ the two floors and the [disk estimate](PressureDrift/Bound.lean) bound the energy. If the sign failed along infinitely many cutoffs at a fixed interior point satisfying both floors, [compact extraction](PressureDrift/Extract.lean) would produce a forbidden limiting triple. Consequently, for each $\delta>0$ and $T=1/\delta$, eventually in $i$, at **each** interior point and then eventually in $N$, both floors imply $-v\le\delta$.

Set $c(t)=\min(1,\max(0,t))$. The [remainder](PressureDrift/Excess.lean)
$$
 c\big(c(-v)-\delta(1+G)\big)
$$
vanishes eventually pointwise. Where $G>T$ this follows from clipping alone. Bounded convergence at fixed $i$ leaves at most $\delta(|I|+M)$ in the integrated clipped loss. Let $\delta$ tend to zero. The original interval estimate for the analytic slope now gives, for every fixed $W$ and $\epsilon>0$, eventually in order,

$$
 x\le y,\quad x,y\in I,\quad G(x),G(y)\le W
 \quad\Longrightarrow\quad g(y)\le g(x)+\epsilon .
$$

See [`two_prices`](PressureDrift/Pair.lean) and [`control`](PressureDrift/Control.lean). This argument only assumes control at the two endpoints. It does not turn the pointwise sign into a uniform estimate by interchanging quantifiers.

**3. Moving one point, with no distributional hypothesis on the good set.** Put
$$
 D=3^{4d},\qquad W=\max\bigl(2M/(\alpha-\tau),(M+1)/\eta\bigr).
$$
A point in the initial set has $G\le W$, since $\eta W>M$. Carry a point with this cost and a small upper reading to the preceding row. The rate bounds make the matching function $\xi$ an [allowed stretch](PressureDrift/Transport.lean). Equality of the original sizes and bare couplings gives exactly
$$
 g_{i,N+K}(\xi(y))=D g_{i+1,N}(y).
$$
Only the volume changes. Given a point $x$ for the latter row, set $z=\max(a+C,x)$. Choose $y\in[z,z+\alpha-\tau]$ so that **both** $G_{i+1,N}(y)$ and $G_{i,N+K}(\xi(y))$ are at most $W$. This follows by [averaging their sum](PressureDrift/Stretch.lean) over that interval. With a starting reading and endpoint loss each at most $\epsilon/(2D)$, part 2 gives $g_{i+1,N}(y)\le\epsilon/D$. Thus $\xi(y)\le z-\tau$ carries a reading at most $\epsilon$ and the same cost bound. Each step can start below the left endpoint, because $z$ resets to that endpoint.

[The induction](PressureDrift/Loop.lean) gives the upper location $\max(a+C,a+3C-n\tau)$ for a point in $I$. It uses one row and its successor, with the finite shift $N\mapsto N+K$ reinstated for all sufficiently large cutoffs. Taking $\tau=2C/801$ for $\alpha=C/400$ gives 801 returns. The denominator $\alpha-\tau$ is positive and fixed. This count concerns the proof by transport. We make no claim of a minimum over other proofs.

**4. Full area.** Now $x\le a+C$. For any $b<2C$ keep points of $J$ with $G\le M/(2C-b)$. Their area is at least $b$. Apply part 2 with the larger of this bound and $W$, splitting the requested error equally between the starting value and the increase. [`fill`](PressureDrift/Fill.lean) obtains the sublevel for the original partition functions. The earlier [full-pressure proof](../overlap_pressure_window_20270101/README.md) applies with its common sign weight. The [signed integral theorem](../overlap_signed_pressure_20270101/README.md) gives the absolute conclusion.

## Applications and scope

The original inputs for the rest of the construction, including the same coupling and the chosen common subsequences, are unchanged in [massless](PressureDrift/Massless.lean), [massless averaged](PressureDrift/MasslessAverage.lean), [general](PressureDrift/Open.lean) and [general averaged](PressureDrift/OpenAverage.lean). The `interval_of_…` results retain the interval of witnesses. The `finalAE_of_…` results return `LatticeGap.FinalAE`. The premises replacing `FullPressure` are size, the late P lower witness, the energy sign, the fixed-area test, a common parameter and the original pair of trial readings.

The sign and slope arguments do not prove any of these physical inputs. The sign, trial bounds and area must be supplied independently of the selection and its consequences. The use of two trial readings concerns the bare coupling. In particular, we do not derive the area from those two readings. No complete construction, unconditional gap or change to the shared lists is claimed. See the [verification and open conditions](RECEIPT.md).

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2850 instructions](../overlap_signed_pressure_20270101/README.md#reproduction) and keep all the absolute input directories. Set `$SIGNED` to its verified SignedPressure output directory. Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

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
  --interval "$INTERVAL" \
  --signed "$SIGNED" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
