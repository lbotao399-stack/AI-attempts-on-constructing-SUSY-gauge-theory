# A full interval of couplings from finite vacuum comparisons

On the coupling interval $J=[x_0+C,x_0+3C]$ of length $2C$ we obtain the original [`LatticeGap.FinalAE`](../lattice_gap_statement_20261229/LatticeGap/Final.lean) **conditionally**. The extra requirement relative to [#2845](../overlap_selected_vacua_20270101/) is that the floor for the integral of the thermal fraction approach $2C$. The same comparison weights must give the energy sign bound. We give tests directly on the finite partition functions, prove the full floor under the original twist and sign assumptions and retain the measurements and the masses in the conclusion.

| Branch | Ordered limit and witnesses | Gap application |
| --- | --- | --- |
| Zero, direct | [`interval_of_massless_stages`](PressureWindow/Massless.lean) | `finalAE_of_massless_stages` |
| Zero, averaged | [`interval_of_massless_averaged_stages`](PressureWindow/MasslessAverage.lean) | `finalAE_of_massless_averaged_stages` |
| Residual, direct | [`interval_of_open_stages`](PressureWindow/Open.lean) | `finalAE_of_open_stages` |
| Residual, averaged | [`interval_of_open_averaged_stages`](PressureWindow/OpenAverage.lean) | `finalAE_of_open_averaged_stages` |

All names here are in `PressureWindow`. [`RealInterval`](PressureWindow/Interval.lean) retains the conclusion before the gap implication. Family existence, the estimates on that family, the physical reconstruction and the nonvanishing inputs in the construction are still required. The [type and dependency audit](RECEIPT.md) describes the change precisely.

## A test before the cutoff

Fix the lattice step $d=lK>0$, $x_0=F.\mathrm{lo}$ and the original common disk. Assume room up to $x_0+4C$ and the holomorphy and size bound `PartitionSize`. Write $A=Z_A$, $P=Z_P$ at coupling $x$, period $id$, cutoff $N$, and $V_i=L_{id}^4$. Use unnormalized Lebesgue measure. The letters $i,N$ below are never interchanged. “Late” means all sufficiently large $i$, then all sufficiently large $N$ depending on $i$.

For any desired length $\eta$, [`Test`](PressureWindow/Tests.lean) asks that for every deficit cap $B$ and every $\epsilon>0$, each sufficiently large $i$ admit **one** $0<t\leq1$ with the following properties.

1. $-\log t\leq \epsilon V_i$.
2. At every interior coupling in $(x_0,x_0+4C)$, on every cutoff subsequence admitting the original joint limits $(H,r,e)$ at $id$ with $H\leq B$, one has $-e\leq\epsilon(1+tr)$.
3. For all sufficiently large $N$, a measurable subset of $J$ of length at least $\eta-\epsilon$ satisfies $tP\leq A$. The subset can depend on both indices. Its measure is in the original variable.

[`uniform_iff`](PressureWindow/Endpoint.lean) proves equivalence with a single sequence $u_i$ of positive weights at most one for which $-\log u_i/V_i\to0$, the same sign estimate holds eventually for every $B,\epsilon$, and for **every** $b<\eta$ one has, late,

$$
\int_J \frac{A}{A+u_iP}\,dx\ \geq b.
$$

In particular the second test cannot use an independently chosen weight. The equivalence allows an intermediate form in which each $b<\eta$ has its own sequence satisfying the sign test and this one floor.

* [From floors to sets](PressureWindow/Necessary.lean). Choose $b=\eta-\epsilon/2$ and a small fixed multiplier $\delta\leq1$ with $\delta |J|\leq\epsilon/2$. Where $\delta u_iP>A$ the original fraction is at most $\delta$. Use the sign with tolerance $\epsilon\delta$ before shrinking the weight. The fixed extra logarithm divided by $V_i$ vanishes.
* [From sets to floors](PressureWindow/Diagonal.lean). Choose $a_i\to0$ sufficiently slowly to apply the tests at cap $1/a_i$, tolerance $a_i^2$ and to have $-\log a_i/V_i\leq a_i$. At weight $a_it$ the price is at most $2a_i$, the sign tolerance is $a_i$, and the integral is at least $(\eta-a_i^2)/(1+a_i)$. [Both estimates](PressureWindow/Mass.lean) use the same $A,P$ throughout.

[`fixed_iff`](PressureWindow/Original.lean) recovers the earlier positive-floor comparison with its sign when some $\eta>0$ works. [`full_iff`](PressureWindow/Five.lean) takes $\eta=2C$ and keeps the three other conditions `PartitionSize`, `LateFloor` on $P$ and `Narrow`. The result is `FullPressure`. Its [consequence for the old test](PressureWindow/Five.lean) still gives every original input for the selected-vacua proof.

## Relation with the physical estimates

With `EnergyNonneg`, [`area_iff`](PressureWindow/Sublevel.lean) replaces the three tests by a statement without weights. For every $b<\eta$ and $\epsilon>0$, the set

$$
\{x\in J : P\leq e^{\epsilon V_i}A\}
$$

has measure at least $b$ late. For sufficiency take $t=e^{-\epsilon V_i}$. For necessity use a floor strictly between $b$ and $\eta$. Outside this sublevel set the weighted fraction tends to zero uniformly. This direction does not use `EnergyNonneg`.

For the original `TwistBound`, [`twist_band`](PressureWindow/Twist.lean) gives the stronger conclusion with $RA$ in place of $e^{\epsilon V_i}A$ for each fixed $R>1$ and $b<|J|$. The argument matters because the twist error is additive in the compensated units. Set $p=e^{-w}P$, $a=e^{-w}A$. The [P expense estimate](../overlap_vacuum_share_20261231/VacuumShare/Expense.lean) gives a uniform bound $M$ on the integral of $\exp(\theta(-\log p)/V_i)$ for some $\theta>0$. Fix $\delta=(|J|-b)/(M+1)$. At each relevant period take the additive tolerance

$$
(1-R^{-1})\exp[-V_i\log(1/\delta)/\theta].
$$

This is positive at fixed $i$. The [uniform cutoff comparison](../overlap_vacuum_share_20261231/VacuumShare/Uniform.lean) applies. Where $P>RA$, the [expense](PressureWindow/Exceptional.lean) is at least $1/\delta$. The lost length is at most $\delta M$. This gives full area even for the unweighted row sign allowing $-e\leq\epsilon(1+r)$, by using $R=2$ and reducing the sign tolerance first. In particular [`full_of_original`](PressureWindow/Five.lean) applies with the original energy sign in [Energy.Family](../lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean).

## Couplings and trajectories

[`closed_area`](PressureWindow/Union.lean) takes a **countable union** of measurable sets from #2845 with lengths approaching $\eta$ from below. Membership in any one set suffices for the selected programme. No intersections of unrelated cutoff tails or measurable choices of limits are required. The union has length at least $\eta$ even if there is no integral floor equal to $\eta$. At $2C$ it has full measure in $J$. This gives the countable side tests, energy selection, and the retained reconstruction of #2845 almost everywhere in $J$.

In the exact-zero case the [coupling family](PressureWindow/Window.lean) is fixed first, with the given bare trajectory and zero masses everywhere. For almost every coupling it has the ordered limit on some axes, with vacua and a nonzero common square. The axes can be thinned to exceed any prescribed lower bounds. These assertions use the original order of selection, including the cutoff limit at fixed period.

In the general case one may specify **any** template trajectory at each coupling with the given lattice and bare coupling, and any lower bounds on the two sequences. At every successful coupling choose a resolved limit. Thin both axes to exceed the bounds, retaining its vacua and square by [stability](../overlap_selected_vacua_20270101/SelectedVacua/Thinning.lean). Copy the masses only on that last Cartesian grid. All other entries are those of the template. Both sets of entries give the required vanishing of $m\beta^n/a$ at each fixed period for every $n$, so the [combined row](PressureWindow/Patch.lean) does too. The new family keeps all spacings, sides and bare couplings, including the common rate. The [construction](PressureWindow/Grid.lean) and [subsequence argument](PressureWindow/Retain.lean) extend the zero-fill proof of [FaeFill](../overlap_reconstructed_sectors_20261230/FaeFill.lean), [FaeRestore](../overlap_reconstructed_sectors_20261230/FaeRestore.lean) and [FaeFamily](../overlap_reconstructed_sectors_20261230/FaeFamily.lean).

The two branches have different quantifiers. The general branch allows a changed mass on the final grid. Neither branch asserts that a single pair of axes, a single vacuum, or a common value of the square works for all couplings. The conclusion is for $J$, with no extension to the rest of the original closed interval.

The physical references are [Vacuum energy, Lemmas 1, 2, 6 and 7 and Theorem 1](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md) and [Division periods](../overlap_adjoint_20261205/overlap_division_periods_dec24.md). The diagonal and the tilted sign use [PressureRatio](../overlap_pressure_ratio_20261231/). This is a separate formal result on adjoint overlap, #305 E15.2, Group 6 of #1686. It makes no score change. Operator Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2845 instructions](../overlap_selected_vacua_20270101/README.md#reproduction) and keep all the absolute input directories. Set `$VACUA` to its verified SelectedVacua output directory. Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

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
  --vacua "$VACUA" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
