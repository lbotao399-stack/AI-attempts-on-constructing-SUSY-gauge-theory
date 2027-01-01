# Subextensive comparison and the original energy

## Statement

Use the common trajectory, disk and lattice hypotheses of [the five-estimate selection problem](../overlap_vacuum_share_20261231/PROOF.md). The physical source is [Vacuum energy, Lemmas 1–3, §5 (15)–(16), Lemma 7 and Theorem 1](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md). [Family.lean](../lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean) fixes the normalization. We prove selection at one coupling satisfying any given countable list of almost-everywhere tests. We make no assertion that the original energies vanish at almost every coupling along a fixed period sequence.

On row $(id,N)$ put $A=e^{-w}Z_A$, $P=e^{-w}Z_P$, $r=P/A$, $V_i=L(id)^4$, where $d=lK>0$. Keep the two original geometries and the common subtraction. The original A and [P positivity](../overlap_magnetic_vacuum_20261231/README.md) justify all real quotients. Work on the strip $[a,a+4C]$ and its inner window $J=[a+C,a+3C]$. The size and holomorphy, late P point and real matching are unchanged from [#2620](../overlap_vacuum_share_20261231/README.md).

Choose $0<u_i\le 1$ independent of $N,x$ such that

$$
\tau_i=-\frac{\log u_i}{V_i}\longrightarrow 0,\qquad
\int_J f_i\ge\eta>0,\qquad f_i=\frac{1}{1+u_i r}.
$$

The integral bound holds for every sufficiently large $i$, then for every sufficiently large $N$ depending on $i$. For each original A deficit cap $B$ and every $\epsilon>0$ require on every sufficiently late retained period, throughout the open strip, that every original cutoff limit $(H,r_*,e_*)$ with $r_*>0$ and $H\le B$ satisfy $-e_*\le\epsilon(1+u_i r_*)$. This sign concerns the same $u$ as the comparison. Its quantifier includes every further strictly increasing cutoff subsequence. See [Fraction](PressureRatio/Fraction.lean) and [Inputs](PressureRatio/Inputs.lean).

## 1. A test with no unknown weights

We prove [sublevel_iff](PressureRatio/Equivalence.lean) for the comparison alone.

Suppose the sublevel condition in the [statement](README.md#what-changes) holds with length $\eta$. For each $i$ choose the largest $n\le i$ such that the bound at $\epsilon=1/(n+1)$ holds for every sufficiently large $N$. Use $n=0$ by default. For each fixed $m$, the test at $m$ eventually holds and $m\le i$. Hence $n(i)\to\infty$ and the selected bound is eventually valid. With $\epsilon_i=1/(n(i)+1)$ and $u_i=e^{-\epsilon_i V_i}$, the integrand is at least $1/2$ on the selected set. The integral bound is $\eta/2$. This [diagonal choice](PressureRatio/Slow.lean) is made before the cutoff limit. No rate of growth of the cutoff threshold is needed.

Conversely assume the integral bound and fix any $\epsilon>0$. On the complement of the sublevel set,

$$
f_i\le e^{-(\epsilon-\tau_i)V_i}\le e^{-\epsilon V_i/2}
$$

eventually, uniformly in $N$. Since $V_i\to\infty$, the integral there is at most $\eta/2$ for late $i$. On the set itself $f_i\le1$, giving length at least $\eta/2$. Its measurability follows from the real restrictions of the disk functions and the common positive factor. See [Small](PressureRatio/Small.lean) and [Mass](PressureRatio/Mass.lean).

The original uniform energy sign at bounded deficit implies the scaled sign for every such choice. This gives [of_area](PressureRatio/Inputs.lean). If only a weighted sign is known, the diagonal choice must be checked against it. Taking $u_i=1$ proves [of_share](PressureRatio/Inputs.lean) for all five inputs of #2620 without using a stronger sign hypothesis.

## 2. Obtaining two real lower bounds at one point

The late P point can lie anywhere in the original interval. Its analytic moment estimate gives fixed $\theta>0,M<\infty$ with $\int_J P^{-\theta/V_i}\le M$ on all late rows. Choose $\delta>0$ with $\delta(|J|+M)<\eta$. At a point of positivity of $f_i-\delta-\delta P^{-\theta/V_i}$ we have

$$
P>e^{-V_i\log(1/\delta)/\theta},\qquad A>\delta u_i P .
$$

Eventually $\tau_i<1$ and $V_i\ge1$, so a single enlarged deficit cap works for both functions at the same point. This is [prepare](PressureRatio/Pair.lean).

Pass to a late initial period and discard a finite prefix of the first cutoff row as in [Grace](../overlap_vacuum_share_20261231/VacuumShare/Grace.lean). The completion on the few unusable cutoffs of each subsequent fixed row is the matched completion of [#2545](../overlap_first_period_20261231/README.md). At each fixed retained period the completed functions eventually agree with the physical ones at translated indices. For initial translates $a_0,b_0$ the weight becomes $u_{a_0+i}$, the volume stays $L((a_0+i)d)^4$, and the cutoff becomes $b_0+N$. [Display](PressureRatio/Display.lean) transfers the integral, sign and vanishing log cost with these exact indices.

## 3. Frozen models and the moving diagonal

On a whole array with a **fixed** scalar $0<t\le1$ use

$$
D=A(A+tP),\qquad Q=AtP,\qquad z=\frac{Q}{D}=\frac{tr}{1+tr}.
$$

The bare ratio function becomes $tq/(1+tq)$. A constant multiplier does not alter a logarithmic derivative. The [product calculation](../overlap_vacuum_share_20261231/VacuumShare/Balance.lean) gives $\widetilde e=(1-z)e$. The matched bare-parameter identities are valid on this frozen array. We use countably many such arrays, one for each $t=u_j$. The moving diagonal takes period $i$ from the array with $j=i$. In general its two neighboring rescaled ratio functions are different, even after matching the bare parameters.

At a fixed period, a positive limit of $D$ and the upper bound $D\le A\exp(UV_i)$ give a positive lower bound on $A$. As $A^2=D(1-z)$, any corresponding limit $z_*$ satisfies $z_*<1$. The [inverse calculation](PressureRatio/Undo.lean) on exactly that cutoff sequence yields

$$
H\le\widetilde H+U,\qquad
r_*=\frac{z_*}{u_i(1-z_*)},\qquad
e_*=\frac{\widetilde e_*}{1-z_*}.
$$

Here $U$ is uniform because $u_i\le1$. In particular $-\widetilde e_*\le\epsilon$ under the scaled sign at the enlarged cap. For a fixed frozen $t$, the unweighted bound follows from $u_i\le1$, and applying it with tolerance $\epsilon t$ suffices for the frozen model. That last argument has constants depending on $t$. It is used only to invoke fixed-array lemmas. Every bound needed uniformly on the moving diagonal is proved separately.

Indeed the analytic upper bound is uniform by $t\le1$. The point bounds for $D,Q$ on the diagonal have an additional log cost bounded by $\sup_i\tau_i<\infty$. The same bounds apply to the positive blends $Q+\alpha D$ for $0<\alpha\le2$ with an enlarged upper constant. See [Scale](PressureRatio/Scale.lean), [Envelopes](PressureRatio/Envelopes.lean) and [Controls](PressureRatio/Controls.lean). The real secant bounds for the bare parameter use the original common constants. The [secant proof](PressureRatio/Secants.lean) applies even when the derivative of the ratio vanishes.

## 4. Moving the depth

The [selection argument](../overlap_energy_selection_20261231/) controls the analytic depth $h$ by a logarithmic price. At matched points, the **original** bare ratio $q$ is the same and so is the positive offset $\lambda$. Put $z_j=u_jq/(1+u_jq)$ for the old and new periods. For any two weights in $(0,1]$,

$$
z_{\rm new}\ge u_{\rm new}\frac{q}{1+q}\ge u_{\rm new}z_{\rm old}.
$$

Consequently

$$
V_{\rm new}h_{\rm new}
=\log\!\left(1+\frac{1}{z_{\rm new}+\lambda}\right)
\le V_{\rm old}h_{\rm old}-\log u_{\rm new}.
$$

The depth is nonnegative and $V_{\rm new}\ge2V_{\rm old}$. Thus $2h_{\rm new}\le h_{\rm old}+2\tau_{\rm new}$. [Toll](PressureRatio/Toll.lean) and [Shift](PressureRatio/Shift.lean) use no monotonicity or summability of the weights. For any tolerance, the moving error eventually costs at most half of it. Use the other half in the preceding row's small-loss estimate. [Absorb](PressureRatio/Absorb.lean) carries out one step, and [Histories](PressureRatio/Histories.lean) inducts for a fixed finite length before letting the length increase. The cutoff translation by $K$ is retained at each step.

## 5. One point and a common cutoff

[Montel extraction](PressureRatio/Montel.lean) uses the countable index consisting of the frozen weight, period, cutoff shift and one of two functions. Thus a single increasing cutoff subsequence supplies all the required analytic limits. The [deficit moment](PressureRatio/Expense.lean) is uniform on the diagonal. It controls the high-deficit exceptional set. At bounded deficit use the transformed sign from §3 and the common real secant bounds. [Negative](PressureRatio/Negative.lean) first bounds the clipped negative velocity in every analytic limit. A contradictory cutoff sequence would admit just such a limit, so the negative loss vanishes in the required order. The [history argument](PressureRatio/Transfer.lean) gives vanishing positive loss on the inner window. Together they give [convergence in measure](PressureRatio/Mean.lean) and then a period subsequence with almost-everywhere convergence. [Common](PressureRatio/Common.lean) keeps the pointwise cutoff extraction for actual energies common to the periods.

The inverse formula still divides by $1-z_*$. Along the chosen period subsequence the limiting complements retain their positive integral lower bound by bounded convergence at each fixed period. Their simultaneous large values with bounded deficit recur on a set meeting the prescribed full-measure tests. This is [recurrent](PressureRatio/Crossing.lean), using the uniform exponential moment of the deficit. Choose one such point, then thin the periods so $1-z_*>\delta'>0$ and $\widetilde H$ stays bounded there. Now $|e_*|\le|\widetilde e_*|/\delta'\to0$. No uniform bound on $r_*$ is needed.

[Selection](PressureRatio/Selection.lean) and [Choice](PressureRatio/Choice.lean) restore the original coupling and the translated period and cutoff sequences. Every cutoff assertion is for a fixed selected period. The period limit is taken afterwards. The four consumers use the original existence and gap statements with no new hypothesis on the selected field.

## 6. Analytic boundary cases

Use the [analytic rows of #2620](../overlap_vacuum_share_20261231/VacuumShare/Boundary.lean). At $t>0$ the real ratio is $\exp(1+t e^{i-x})$, the original volume is $e^i$, and the original energy is $3t e^{-x}/(4\pi^2)$ at every cutoff. With $u_i=\exp(-t e^i)$ the weighted complement is bounded below on $[1,3]$ by $1/(1+\exp(1))$. The price per volume is exactly $t$. Every fixed coupling retains positive energy, however small the positive $t$.

For $t=1$ keep the same functions and change the abstract volumes to $e^{2i}$. The price per volume becomes $e^{-i}$, the sign still holds, and the weighted test succeeds. The unweighted complement tends uniformly to zero on $[1,3]$. [Sharp](PressureRatio/Sharp.lean) proves both statements. This separates analytic hypotheses and identifies a failure at extensive cost. It makes no assertion that these rows obey the microscopic lattice formulas.
