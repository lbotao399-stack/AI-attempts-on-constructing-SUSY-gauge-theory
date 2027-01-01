# From a fitted column to the measured lattice field

[Fixed.exterior](NativeFlow/Fixed.lean) gives the exterior test on the **chosen** renormalization in [#2823](../lattice_gap_open_20261230/). [PhysicalTurn.row](NativeFlow/StartOutput.lean) identifies its smeared exterior value configuration by configuration. The comparison uses one fit, two scale intervals and one terminal stencil, with the lattice units fixed by the same trajectory. The initial raw normalization enters once.

This is a conditional way to supply the test. The physical construction still has to identify the arrays, prove the local tests and show that the fitted combination describes the selected fields. A short distance comparison of some expectations alone does not give the last identification.

## Space, profile and raw units

Write $a_s=\mathrm{tr}.a(s)>0$, take positive integers $b_s$ and put $\rho_s=b_s^2a_s$. For each doubled weight $d$ fix $r,q,K$ before the period, then the cutoff. Put $t=q+2K$. A [history](NativeFlow/History.lean) records the start at $t$, a terminal map $F$ in lattice units and the intervals $R$ from $r$ to $q$ and $W$ from $q$ to $N$, where $r\le q\le t\le N$. On each interval [Track.next](NativeFlow/Track.lean) requires

$$
  S_s.\mathrm{spacing}=a_s/a_{s+1},\qquad
  S_s.\mathrm{ratio}=\rho_{s+1}/\rho_s.
$$

Both products telescope. They serve different purposes. The first fixes the fourth powers in [Columns (7)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md#L605-L635). The second is the profile factor in (6), to the power of the input derivative order.

The [projected Wick seed](../overlap_reading_fit_20270101/) and start transfer live in the initial chart. Take the transfer **before** multiplying the raw start by $M_{q,t}^{n/2-4}$ for an input of doubled weight $n$. [place](NativeFlow/RawStart.lean) inserts $(a_q/a_t)^{n/2-4}$ on that transfer. It does not change the columns used to solve the reading problem. This is [Short distance (6)–(8)](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md#L162-L190). For inputs already so normalized use [Matched](NativeFlow/Delivery.lean) directly.

In [Short distance (3),(4)](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md#L103-L121) a jet of order $h$ at $q$ acts on $a_q^h\partial^\gamma f$. In Columns it acts on $\rho_q^h\partial^\gamma f$. Multiply the Short coordinate by $(a_q/\rho_q)^h=b_q^{-2h}$ on input, and use the inverse for output expressed back in Short units. [extra_profile and returned](NativeFlow/Convert.lean) give the change of units also for a derivative on a fitted field. On a pure label $v$ with no derivative the input multiplier is one. Write $x$ for the resulting fit in Columns coordinates.

## Cancel the common interval before testing the phase

Let $P_R$ be the ordered matrix mapping the $q$ coordinates to the $r$ coordinates, with the fourth powers removed. Let $\mathcal L_R$ denote the corresponding forward map including them. The reference reading equations determine

$$
 y=a_r^{-4}\mathcal L_R^{-1} x=a_q^{-4}P_R x.
$$

[History.prolong](NativeFlow/Identification.lean) proves equivalence, for a pure label satisfying the start hypotheses, with

$$
 a_r^4\mathcal L_{R\,\Vert\, W} y = \mathcal L_W x .
$$

The factor $a_r^4$ is the one in [Products (3)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md#L186-L205), extended by linearity to a combination. The history uses the identical ordered $R$ in forming the reference and propagating it back. No phase test is needed there. Using two independent reference matrices would invalidate the cancellation.

Set $z=a_N^{-4}\mathcal L_W x=a_q^{-4}P_W^{-1}x$. [History.value](NativeFlow/History.lean) proves this formula for the argument of the terminal map. For a list of directions $\gamma$, sum $F_{n_j}(z_j)$ over all indices with those directions, multiply by $\rho_N^{|\gamma|}$ and scale each raw word $\ell$ by $a_N^{\mathrm{wordWeight}(\ell)/2}$. Thus the [exact coefficient multiplier](NativeFlow/Power.lean) is

$$
 b_N^{2|\gamma|}a_N^{|\gamma|+\mathrm{wordWeight}(\ell)/2}.
$$

All other factors, including any $h^{-k}t_N^{-n}$ from [Fields (4)](../overlap_adjoint_20261205/overlap_fields_all_dimensions_dec25.md#L128-L145), belong to $F$. The scaling preserves the filtration and commutes with the quarter turn. [physical](NativeFlow/Lattice.lean) cancels it inside the original polynomial evaluation at spacing $a_N$. The reciprocal fourth power in $z$ cancels the site volume already in the original smear. [History.meaning](NativeFlow/Smear.lean) therefore gives the sum over sites and jets of the lattice-unit stencil on $\mathcal L_W x$ multiplied by $\rho_N^{|\gamma|}\partial^\gamma f$. [factor_sum](NativeFlow/StartOutput.lean) exhibits the raw start multiplier exactly once in this sum.

## What must still be checked on a history?

For each fixed $d$, for every sufficiently late period $i$ and then every sufficiently late $N$, take **one** history with the specified $r,q,t$.

1. Supply the [initial sample test and the layer tests](../overlap_visible_flow_20270101/) on $W$. These use the same pivots as the actual matrices. The terminal maps at $0<n\le d$ must have raw weight exactly $n$ and obey the [signed inversion test](NativeFlow/Inversion.lean). On that weight the inversion test is equivalent to the spin test by the raw grading identity. This use of exact weight is stronger than a filtration bound. [Matched](NativeFlow/Delivery.lean) also accepts the direct spin test without exact weight.
2. For each basis label of weight $d$, solve the reference matching equations on the normalized start. Compare **every** derivative component with the chosen $D$ at this $i,N$. The [integrated condition](NativeFlow/StartOutput.lean) requires that the difference, evaluated at every configuration and site and passed to the exterior algebra, vanish. Here “integrated” refers to the transport through the two intervals. Equality just after a vacuum average is insufficient for the proof.
3. [local_basis](NativeFlow/Local.lean) extends this comparison by linearity. The exact error identity and stability of the exterior kernel give the quarter turn on pure labels. [Fixed.exterior](NativeFlow/Fixed.lean) takes the original ordered limits. [Fixed.charge](NativeFlow/Fixed.lean) uses the supported index theorem only at the final application. It keeps the same generator set and the very same map $o.R0$.

As a separate consequence, [Fits.exterior_value](NativeFlow/OnBox.lean) gives equality on every Schwartz smear. [Fits.ordered](NativeFlow/Products.lean) applies the ordering to the uncentered smears. [correlation](NativeFlow/Products.lean) handles an arbitrary finite list after subtracting the actual means. This preserves order, coincidences, mass and the common vacuum denominator. Each slot needs the comparison at that same period and cutoff.

The weights, test maps, columns, masks, terminal stencils, trajectory registration, choice of $K$ and the common comparisons demand physical input. In particular these results alone give neither the uniform coefficient bound of a [Renormalization](../lattice_gap_statement_20261229/LatticeGap/Limit.lean) nor convergence of an interacting trajectory. No change to the official scores or open estimate counts.

[Kernel checks](RECEIPT.md) · [Log](VERIFIED.txt) · [Group 6 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8273342826) · [Review question on units](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2831#issuecomment-8273090374) · [Adjoint overlap #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), E15.2. Operator Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2833 instructions](../overlap_visible_flow_20270101/README.md#reproduction) and keep all the absolute input directories. Set `$VISIBLE` to its verified VisibleFlow output directory (no consumer build is needed). Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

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
  --visible "$VISIBLE" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
