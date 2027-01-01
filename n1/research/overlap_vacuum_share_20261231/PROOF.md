# Recovering the original vacuum and energy on a common subsequence

## 1. Statement and source

The quantities are those in [Vacuum energy, Lemmas 1–3, §5 (15)–(16), Lemma 7 and Theorem 1](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md). The formal definitions of the two vacua, the common scalar, the bare parameter and the limits are in [Family](../lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean). We prove a sufficient condition for **selection**. The conclusion here is one point in any prescribed countable intersection of full-measure tests, together with appropriate subsequences. We do not claim the full almost-everywhere conclusion of the source for the original undamped energy.

Use the lattice hypotheses of [#2591](../overlap_trial_shift_20261231/PROOF.md). Write $a$ for the left endpoint of the family, $d=lK>0$, $a+4C\le b$, and $J=[a+C,a+3C]$. On a finite row $(id,N)$ put

$$
V=L_{id}^4,\qquad A=e^{-w}Z_A,\qquad P=e^{-w}Z_P,\qquad
r=P/A,\qquad f=A/(A+P).
$$

Here $A,P$ are positive at real couplings by the original A result and [magnetic positivity](../overlap_magnetic_vacuum_20261231/README.md). The functions on the complex disk are the corresponding continuations supplied by the disk. We need their holomorphy and joint upper bound $\exp(MV)$. We also require the two real slope bounds in the coupling family and the [late matching hypothesis](../overlap_trial_shift_20261231/TrialShift/Narrow.lean). All physical inputs use a single family and disk.

In the next two conditions “eventually” means for every sufficiently large $i$ and, for that $i$, every sufficiently large $N$.

1. Eventually there is a point of the original interval with $P\ge\exp(-BV)$, for one finite $B$.
2. Eventually $\int_J f\ge\eta$ for some fixed $\eta>0$. Equivalently, a fixed positive length in $J$ has $Z_P\le T Z_A$ for some finite $T$ independent of the row. Indeed, take any $s\in(0,1)$ with $s|J|<\eta$. Then $|\{f>s\}|\ge\eta-s|J|$ since $f\le1$. Conversely such a length gives the bound by integration of $1/(1+T)$ there.

The fifth family estimate is the [sign condition](VacuumShare/Sign.lean). For every finite deficit cap and every $\epsilon>0$, at every sufficiently large retained period, take any $x\in(a,a+4C)$ and any increasing cutoff sequence realizing the original three limits with positive ratio $r$ and deficit at most the cap. Then $-e\le\epsilon(1+r)$. The cap is on the **original A deficit**. No assumption about a sign at finite cutoff is used.

## 2. Finite rows

Apply the [analytic moment estimate](VacuumShare/Expense.lean) to the magnetic continuation, using the first real point even if it lies outside the strip. There are fixed $\theta>0$ and $M_0<\infty$ such that eventually

$$
h=\exp(-\theta\log P/V),\qquad \int_J h\le M_0.
$$

Choose $s>0$ so small that $s(|J|+M_0)<\eta$. Then $\int_J(f-s-sh)_+>0$. A point of positivity satisfies $f>s$ and $h<1/s$, hence

$$
P>\exp\bigl(-V\log(1/s)/\theta\bigr),\qquad A>sP.
$$

As $V\ge1$ both vacua have lower bounds $\exp(-B'V)$ at **that same point**. See [Excess](VacuumShare/Excess.lean), [Ticket](VacuumShare/Ticket.lean) and [Cost](VacuumShare/Cost.lean). This supplies the two lower bounds on the smaller interval $[a,a+4C]$ even though the point in input 1 may vary with $i,N$.

Choose the first retained period late enough for the lower bounds and matching. At that first period discard a finite initial segment of cutoffs. At each fixed following period all sufficiently late cutoffs are usable. For the other cutoffs use the [anchored rows](../overlap_first_period_20261231/FirstPeriod/Prefix.lean) of [#2591](../overlap_trial_shift_20261231/TrialShift/Lane.lean), retreating to a position where the entire required prefix is usable. This preserves the matching identities needed at every index in the auxiliary model. At each fixed period the array eventually equals the physical array with the chosen index translations. [Grace](VacuumShare/Grace.lean), [Rows](VacuumShare/Rows.lean), [Detect](VacuumShare/Detect.lean) and [Sign](VacuumShare/Sign.lean) verify these uses.

## 3. A pair with a bounded ratio

Use the products

$$
D=A(A+P),\qquad Q=AP,\qquad z=Q/D=\frac r{1+r}.
$$

The new comparison $Q\le D$ holds algebraically on the real interval. Complex size follows by multiplication and $V\ge1$. The joint real point supplies the two lower bounds. The lattice parameter, volume and matching stay fixed. For the bare ratio function replace $q$ by $q/(1+q)$, so the same-index identity across matched lattices still holds. This is an auxiliary analytic calculation only.

At a real coupling the energy is the bare logarithmic derivative multiplied by $-3/(4\pi^2 V)$. The [chain rule](VacuumShare/Balance.lean) gives $\widetilde e=(1-z)e$. Suppose the products have the three cutoff limits at one fixed period, so $D\to\exp(-V\widetilde H)>0$, $z\to z_*>0$ and $\widetilde e\to\widetilde e_*$. There is a uniform $U$ such that $A+P\le\exp(UV)$. The inequality $D\le A\exp(UV)$ excludes $z_*=1$ since $A^2=D(1-z)$. Thus on the **very same sequence**

$$
A\ \longrightarrow\ \sqrt{\exp(-V\widetilde H)(1-z_*)}
=\exp(-VH),\quad H\le\widetilde H+U,\qquad
r\ \longrightarrow\ \frac{z_*}{1-z_*},\qquad
e\ \longrightarrow\ \frac{\widetilde e_*}{1-z_*}.
$$

This is [Root](VacuumShare/Root.lean) and [Invert](VacuumShare/Invert.lean). In particular the original weighted sign estimate at the enlarged cap gives $-\widetilde e_*\le\epsilon$. This supplies the ordinary sign field for the auxiliary analytic pair without assuming a uniform bound on the original limiting ratios. [Auxiliary](VacuumShare/Auxiliary.lean) supplies the remaining hypotheses of the [real slope argument](../overlap_real_slopes_20261231/README.md).

## 4. Two simultaneous bounds after the cutoff limit

Selecting a subsequence on which $\widetilde e_*$ tends to zero is insufficient by itself. A vanishing $1-z_*$ could cancel the energy one hopes to recover. It is also insufficient to find a different subsequence for each desired bound.

First apply [real_extract](../overlap_real_slopes_20261231/RealSlopes/Pair.lean) to the auxiliary pair. It supplies common cutoff limits for all periods and the required cutoff shifts. At each period $1-z$ is between zero and one and has the prescribed limit almost everywhere. [Average](VacuumShare/Average.lean) passes its integral to the limit by dominated convergence. Now [real_common](../overlap_real_slopes_20261231/RealSlopes/Common.lean) supplies an increasing period sequence $q$ on which almost every point admits a further common cutoff thinning realizing all the energy limits with $\widetilde e_{*,q(n)}\to0$. This thinning preserves the two limiting partition functions.

On this period sequence put $f_n=1-z_{*,q(n)}$ and $h_n=\exp(\theta'\widetilde H_{q(n)})$. The auxiliary [analytic moment theorem](../overlap_real_slopes_20261231/RealSlopes/Moments.lean) gives $\theta'>0$ and $\int_J h_n\le M_1$ for all $n$. Also $\int_J f_n\ge\eta$ eventually. Choose $s>0$ with $s(|J|+M_1)<\eta$. The functions

$$
R_n=(f_n-s-sh_n)_+
$$

lie in $[0,1]$ almost everywhere and their integrals are eventually bounded below by a positive constant. On any prescribed full-measure set there must be a point where $R_n>0$ infinitely often. Otherwise $R_n\to0$ almost everywhere, contradicting dominated convergence. Take the intersection with the good set for the cutoff limits and all the given tests. At the selected point pass to the corresponding increasing subsequence of $q$. Every retained period satisfies

$$
1-z_*>s,\qquad
\widetilde H<\log(1/s)/\theta'.
$$

This is [Returns](VacuumShare/Returns.lean) and [Crossing](VacuumShare/Crossing.lean). By §3, $|e_*|\le|\widetilde e_*|/s$ and $H\le U+\log(1/s)/\theta'$. [Original](VacuumShare/Original.lean) recovers all the undamped limits. [Choice](VacuumShare/Choice.lean) then undoes the index translations and applies [restore](../overlap_first_period_20261231/FirstPeriod/Restore.lean) with the original scalar $w$. There is no change of vacuum measure in the resulting lower bound.

## 5. Comparison with the old assumptions

At each fixed period the old pointwise upper comparison is additive on the compensated partitions. [Uniform](VacuumShare/Uniform.lean) first makes it uniform in the real coupling for that fixed period. If it failed, choose offending points and a cutoff sequence. The size estimate gives a normal family for $P-A$ on the disk. A compactly converging subsequence and a converging sequence of offending points would contradict the additive estimate at their limit. Neither convergence nor the required cutoff threshold is asserted uniform in the period.

Given $\gamma<1/2$, take $\max(0,\gamma)<\alpha<1/2$ and choose $s>0$ so small that $s(|J|+M_0)<(\alpha-\gamma)|J|$. For each late period take the additive error

$$
(1-2\alpha)\exp\bigl(-V\log(1/s)/\theta\bigr).
$$

Where $h<1/s$ this yields $A\ge 2\alpha P$ and hence $f\ge\alpha$. Elsewhere $sh\ge1$. Integrating $\alpha-f\le s+sh$ proves the [eventual lower bound](VacuumShare/Half.lean) $\gamma |J|$ for the share integral. In particular [of_localfive](VacuumShare/Inputs.lean) follows, since the old point floor implies the late one and the old sign estimate implies the weighted one.

## 6. Boundaries

* In the original family and disk types change the common subtraction at period index zero by adding $N$ and multiply its two continuations by $e^{-N}$. All other rows and the entire bare coupling are unchanged. The disk size estimate persists. The old period-zero lower bound fails because $e^{-N}\exp(MV_0)$ tends to zero. [Omission](VacuumShare/Omission.lean) and [Separation](VacuumShare/Separation.lean) prove this relative to the existence of an input satisfying the new hypotheses. This example concerns only the normalization freedom of the interface.
* The following examples concern the analytic model before any lattice realization. Use $V_i=e^i$, $x\in[0,4]$, $C=1$, $k=K=1$, $b_i(x)=x-i$, $A_i=1$ and $P_i(x)=\exp(1+t\exp(i-x))$, where $i$ is an integer index. They are independent of cutoff. On the disk of radius 32 the size exponent $1+t\exp(32)$ suffices for $t\ge0$. The shift is $x\mapsto x-1$, and the common bare ratio function is $u\mapsto\exp(1+t\exp(-u))$.
* At $t=0$, $f=1/(1+\exp(1))$. The share test holds and pointwise additive comparison fails. At $t>0$ the original energy is $3t\exp(-x)/(4\pi^2)$ at every period. The sign and joint point conditions hold, but no thinning at any real point yields zero energy. The integrated condition must fail and indeed $f\to0$ uniformly on $J$. See [Example](VacuumShare/Example.lean), [Control](VacuumShare/Control.lean), [Persistent](VacuumShare/Persistent.lean) and [Boundary](VacuumShare/Boundary.lean).

The last examples separate analytic tests. They do not assert that either behavior occurs on the interacting SU(2) family. For that family an outstanding task is to bound the size of the real set where the magnetic vacuum stays within a fixed multiple of the A vacuum, with the required quantifier order. The open programme and field inputs downstream of selection are unchanged.
