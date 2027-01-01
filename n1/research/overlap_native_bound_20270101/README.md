# A uniform coefficient bound for the fitted lattice fields

[Estimated.build](NativeBound/Build.lean) constructs a [Renormalization](../lattice_gap_statement_20261229/LatticeGap/Limit.lean#L69-L81) from the starting readings, local inverse estimates and terminal coefficients of the histories of [#2838](../overlap_native_flow_20270101/). This proves the two obligations on the map, including the bound **simultaneously for every period**. For a chosen bare lift the map is unique subject to the stated formula on every lattice. Different early choices have [the same lattice limits](NativeBound/Limits.lean).

[Schedule.supply](NativeBound/Supply.lean) uses the logarithmic widths and finite terminal templates. Given the rotation tests on that same family it also proves the exterior test of [#2823](../lattice_gap_index_root_20270101/). All these assertions are conditional. In particular the physical estimates, tests and identification with the map used by the other fields still require proof.

## The estimate

Write $d$ for twice the dimension, $k=|\gamma|$ for the number of profile derivatives and $w(l)$ for twice the dimension of the ordered word $l$. Fix a label $v$ of pure weight $d$, a list $\gamma$, a word $l$ and $\epsilon>0$. For the active rows, [InputsAt.power](NativeBound/Endpoints.lean) gives one constant $C$ with

$$
  \left|[l]\,(J_d v)_{iN,\gamma}\right|
  \le C\,a_N^{-\epsilon-(d-2k-w(l))/2}.
$$

The estimate has the same quantifiers and power as `ren_bound`. In particular, when $d-2k-w(l)$ is negative the bound still includes a positive power of $a_N$ before the $\epsilon$ loss.

A [design](NativeBound/Design.lean) fixes a trajectory, widths and the three integers $r_d,q_d,K_d$ for each $d$. It records a history only where the design is active. There $r_d\le q_d\le t_d=q_d+2K_d\le N$. The matrices, raw data and even which cells $(i,N)$ are active may depend on $d$. We use the full label spaces of [LevelFlow](../overlap_level_flow_20270101/), with fixed finite [coordinate norms](NativeBound/Coordinates.lean).

**Starting readings.** The right hand side of the triangular system is the projected raw seed. We bound its values on the homogeneous basis and the unsolved matrix blocks on the corresponding bases, with positive field weights and all allowed profile orders, including the undifferentiated top slot. [matrix_bound](NativeBound/Readings.lean) uses the sum $M$ of the norms of the block readings. The [ordered solve](NativeBound/Sweep.lean) and [placement](NativeBound/Start.lean) give the bound

$$
  \|e^{\rm placed}_q(v)\|
  \le |\mathrm{initialFactor}(q,t,d)|\,(2+M)^{d+1}\,
             \|\mathrm{rawRead}(v)\|.
$$

This keeps the matrix of $e_q$ in the identification of the chosen field, as requested in the [review of #2838](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2838#issuecomment-8273890372). Its entries may depend on $i,N$. The proof charges the initial scalar $(a_q/a_t)^{d/2-4}$ once. The remaining estimate starts at $q$. The common lower interval cancels before norms are taken.

**Local transport.** Write $L_s=a_s/a_{s+1}$ and $\rho_s=b_s^2a_s$. The [one-step input](NativeBound/Step.lean) uses the five-sector tests and the cost $C_s$ of the reference inverses on the relevant space through weight $d$. It requires $C_s\,\mathrm{ceiling}(\mathrm{Unit},d)\,\varepsilon_s\le 1/2$. The [inverse estimate](NativeBound/Inverse.lean) applies [Five.cost](../overlap_level_flow_20270101/LevelFlow/Scale.lean) with radius $\sqrt{L_s}$. Here $L_s\ge1$ and $b_s\le b_{s+1}$ give $\rho_s/\rho_{s+1}\le L_s$, including the derivative weight. Hence the local cost is at most $2C_s L_s^{d/2}$. Each step uses the actual two consecutive spacings. On a subsequence with composite steps these same tests must hold for the composites.

[uniform](NativeBound/Chain.lean) multiplies the estimates in order, allowing the empty interval. For any $\eta>0$ we require $2C_s\le L_s^\eta$ eventually. The finitely many earlier costs contribute a fixed factor depending on the starting level and $\eta$. At $\eta=\epsilon/2$ the resulting estimate for the transported row contains

$$
   D_{q,d,\epsilon}\,(a_q/a_N)^{d/2+\epsilon/2}.
$$

**Terminal coefficient.** [coefficient](NativeBound/Point.lean) reads out a single word of a single profile in lattice units. The conversion from the norm length contributes $b_N^{2k}$, the derivative and field scaling contribute $a_N^{k+w(l)/2}$, and the volume at $q$ contributes $a_q^{-4}$. The other factors are controlled by the sum of finitely many terminal coefficient norms, the placed fit and the transport estimate. All endpoint bounds in [InputsAt](NativeBound/Tests.lean) use a [common envelope](NativeBound/Control.lean) in $N$ for the active periods. The product of these finitely many subpower factors is subpower. Pay it with the remaining $\epsilon/2$. The power in the display follows by [apart](NativeBound/Powers.lean).

**Assembly.** The dimension requirement follows separately from the terminal filtration. [Estimated.priced](NativeBound/Build.lean) now supplies `WeightTurn.Priced` for the active columns. On the other lattices use a fixed bare lift. [WeightTurn.build](../overlap_weight_turn_20270101/WeightTurn/Switch.lean#L58-L64) extends the sum of the projected columns to every label using the exact weight projections. For $v$ of dimension at most $n/2$, only weights $d\le n$ enter. Each price promotes to $n$ since $a_N$ is bounded above. This is the finite sum argument for this particular choice of projections. Arbitrary splittings require their own checks.

## Specialization to the schedule

[Schedule](NativeBound/Schedule.lean) uses a nonincreasing mesh, $x>1$ and the choices of [Step §1](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md#L52-L93) and [Columns (1)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md#L114-L135),

$$
 x_s=x+\frac{11}{3\pi^2}\log(a_0/a_s),\quad b_s=\lceil(\log x_s)^2\rceil,\quad
 t_s=x_s^{-1/2}\exp((\log\log x_s)^2).
$$

Here $t_s$ is the gluon scale, distinct from the initial level $t=q+2K$. The width is [nondecreasing and subpower](NativeBound/Widths.lean). A fixed [terminal expansion](NativeBound/Stencil.lean) for each basis slot uses finitely many gauge-invariant, homogeneous atoms in the indicated filtration, with bounded mixing coefficients times $h_N^{-p}t_N^{-m}$. For fixed nonnegative integers $p,m$, $h_N\ge1$ and $t_N^{-1}\le x_N$ suffice for [stencil_cost](NativeBound/Letters.lean). The terms and coefficients must realize that exact terminal map.

This version requires bounded initial readings and a level envelope with $2C_s\le L_s^{1/(100J_{s+1})}$ eventually, $J_s\to\infty$, as in [Columns (10)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md#L735-L757). [later](NativeBound/Plateau.lean) derives every required small loss. The local five-sector estimate and the bound on the reference inverses are hypotheses even in this version. The free stencils and fitted histories still need registration against [Fields (4)](../overlap_adjoint_20261205/overlap_fields_all_dimensions_dec25.md#L128-L146), [Short (6)–(9)](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md#L162-L198) and [Products (3)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md#L186-L205).

## Identifying the selected map and the limits

* [Uses.at_start](NativeBound/Supply.lean) gives exact equality on each active pure label after smearing on each configuration with the initial scalar above. [Reads](NativeBound/Rotation.lean) tests the start, the layer samples and the terminal inversion on a basis. The turn tests only need to hold for each $d$ at all sufficiently large periods and then all sufficiently large cutoffs. The terminal grading follows from the templates. The proof of `Uses.charge` requires that the map selected in the ordered fields agrees with the constructed formula. In particular it is not enough to pick an unrelated map that passes the tests.
* Even without the turn, if the active cells eventually cover each weight in this order, [Uses.agree](NativeBound/Independence.lean) proves that any two choices of the bare extension agree on the **whole** bounded filtration simultaneously. [Uses.correlations](NativeBound/Limits.lean) preserves the ordered product with its original mass and centering, for every list of test functions. [Uses.transfer](NativeBound/Limits.lean) keeps the original box function and all fields of the same `IsLatticeLimit` witness. Existence of that witness remains open.
* [spike_unbounded](NativeBound/Diagonal.lean) changes the coupling of a trajectory on $i=N$ to $N/a_N$. Every fixed period sees at most one change, so the running law and all residual mass limits still hold. Even on $i\le N$ the resulting coupling has no common subpower bound, by taking exponent one. This tests the quantifiers on trajectories alone. It makes no assertion of compatibility with the fitted RG estimates.

[Verification](RECEIPT.md) · [Log](VERIFIED.txt) · [Group 6 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8273751380) · [Adjoint overlap #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), E15.2. Construction research only. No change to the official scores, data conditions or counts of open estimates. Operator Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2838 instructions](../overlap_native_flow_20270101/README.md#reproduction) and keep all the absolute input directories. Set `$NATIVE` to its verified NativeFlow output directory (no consumer build is needed). Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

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
  --native "$NATIVE" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
