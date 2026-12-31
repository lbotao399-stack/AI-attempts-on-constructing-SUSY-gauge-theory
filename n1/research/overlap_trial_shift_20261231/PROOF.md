# Proof of the short-interval criterion

## 1. Which equations are used

In the [occupied trajectory, §2](../overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md#2-solving-all-levels-together), reserve $x_0$ for the fixed starting inverse coupling and use $x$ for the real displacement. At depth $n$, $m_j$ is the stationary increment. Equations (3), (4) and (6) concern

$$
 c_s=x_0-\sum_{j<s}m_j,\qquad
 \Phi_x(v)_s=c_s+x+\sum_{j<s}\Delta_j(v),\qquad
 \beta(x)=\operatorname{Re} b_n(x)-2\kappa,\quad b(x)=\Phi_x(b(x)).
$$

The field theory uses a real solution. Our single-box registration [Sample.reads](TrialShift/Record.lean) requires the actual complex terminal entry to equal the given real bare coupling plus $2\kappa$ on the stated interval. It also checks the radius there. One common $\kappa$ is used in the comparison.

The [original packet](../mass_gap_u03_actual_overlap_fitted_trajectory_20261229/ActualU03TrajectoryPacket948.lean) supplies the box, the solution and the finite bounds, including the $1/400$ contraction in [FitBounds](../mass_gap_u03_actual_overlap_fitted_trajectory_20261229/ActualU03FitBounds948.lean). The input to [Predict](TrialShift/Predict.lean) is a fit and a [recursive history](../mass_gap_u03_actual_scalar_log_offset_dec29/ActualStationaryTrialHistory948.lean) whose corrections agree at every allowed vector in the closed box. Only the evaluated trial needs to be shared between the estimate and the update.

For local data, [Source](TrialShift/Source.lean) and [Record](TrialShift/Record.lean) construct that fit from the numerical scale bounds and the [schedule and presentation of #2119](../lattice_gap_fitted_coupling_20261230/FittedCoupling/Trial.lean), due to @chidafenxiaogui-alt with OpenAI Codex, adopted through #2122. Along a chord of the box, the closed auxiliary disk maps into the open tail domain at every finer coordinate. The two local theorems on correction values and holomorphy give the required bound and differentiability with continuous extension. In this construction the fit uses the recursive correction itself. We still require the physical schedule, presentation, scale bounds and real observation for the actual input. In particular, the test has no new global holomorphy assumption on a computed reset history.

## 2. Two signed readings

Put $u=\Phi_t(v)$ for a trial $v$ in the box and let $r=\|u-v\|_\infty$. The shift of every entry by $x-t$ is exact when the **input** remains $v$. For $E=\|b(x)-u-(x-t)\mathbf 1\|_\infty$, contraction gives

$$
 400 E\le \|b(x)-v\|_\infty \le E+r+|x-t|.
$$

Thus [predict](TrialShift/Predict.lean) gives the terminal signed estimate with denominator 399. This argument uses no comparison of the states of two boxes.

Write $[a,b]$ for the displacement window, $W=b-a$, $C\ge0$. In the shallow box A and deep box B take trials fixed before the target, and sample at $t_A=(a+b+C)/2$ and $t_B=(a+b)/2$. Write $p,q$ for the two real terminal entries of the updates, with residual norms $r_A,r_B$. Use the single [budget](TrialShift/Budget.lean)

$$
 399|p-q|+r_A+r_B+W\le 200 C. \tag{1}
$$

For $a+C\le x\le b$ and $a\le y\le b$, the sum of the distances to the two sample parameters is at most $W-C/2$. Subtract the two predictions before taking absolute values. Equation (1) yields

$$
 |\beta_A(x)-\beta_B(y)-(x-y-C/2)|\le C/2.
$$

Taking $y=x-C,x$ gives [both endpoint bounds](TrialShift/Endpoint.lean) of the original [weak interface](../lattice_gap_open_20261230/LatticeOpen/Weaker.lean). The deep real reading is continuous by [the one-box estimate](TrialShift/Interval.lean) applied with the fixed point itself as trial. The intermediate value theorem gives equality somewhere in the closed interval $[x-C,x]$. With all indices and all targets this implies [the original shift](TrialShift/Family.lean). The [input-top substitute](TrialShift/Pair.lean) would charge each residual at 400 times its price in (1).

[Constant](TrialShift/Constant.lean) and [Examples](TrialShift/Examples.lean) test these distinctions in the actual trial types. Use $x_0=100$, $r_s=64$, $m_j=-D$, $\Delta_j=0$ and the centre trials at depths $n,n+1$. The readings at displacement $x$ equal $100+nD+x$ and $100+(n+1)D+x$ when $\kappa=0$. On $[0,4]$ with $C=1$, matching for all requested targets holds exactly for $0\le D\le1$. The signed test is equivalent to $399|1/2-D|+17/2\le200$. At $D=1/2$ it succeeds and the input-top test fails. At both boundary drifts matching holds and (1) fails. At $D=2$ matching fails even though the individual maps are constant in the trial input. These examples concern the fit hypotheses only.

## 3. A common suffix and local checks

The source for the box alignment is [Vacuum energy, §5, (15)–(16)](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md). The [mesh equality](TrialShift/Tail.lean) follows directly from the two arithmetic identities in §1 of the period construction, as encoded in [Lattices](../lattice_gap_dag_20261229/LatticeDag/Split/Lattice.lean). Put $d=lK$. The depth-$n$ box A at period $i+d$ has the same side in sites as the depth-$(n+K)$ box B at period $i$. We need the match only in the direction A to B. The present result does not require the reverse map, wave equality or identity of all intermediate states. Compare the separate [MatchedScale proof at its own revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c95420b74185eb278b1481d96bebcbe738f1b304/n1/research/overlap_adjoint_20261205/SelectedSector/MatchedScale/README.md) for the exact matching argument. No module of that proof is an input here.

Use $w$ in B and $v_s=w_{K+s}$ in A. Fix the displacement in B at $t_B$. Here and below, $P,Q$ denote the fits of A and B. The [domain test](TrialShift/Domain.lean) uses **only B** to bound

$$
 |w_{K+s}-c^Q_{K+s}|
 \le r_B+|t_B|+(r^Q_{K+s}-r^Q_0)/4.
$$

Consequently $r_B+|t_B|\le r^P_0/4$, $|c^Q_{K+s}-c^P_s|\le r^P_s/4$ and $r^Q_{K+s}\le 2r^P_s$ suffice for the short trial to be in its box. For the original radius profile the last inequality follows from $x_0\ge1$, $\ell\ge0$, $K\ell\le x_0$ by [profile_move](TrialShift/Centers.lean). The separate centre test still matters.

With $g_j=\Delta_j-m_j$, [the exact difference of the two updates](TrialShift/Suffix.lean) is

$$
 D_s = x^P_0-x^Q_0+C/2-\sum_{j<K}g_j^Q(w)
          +\sum_{j<s}\big(g_j^P(v)-g_{K+j}^Q(w)\big).
$$

In particular $p-q=\operatorname{Re}D_n$ and $r_A\le\sup_s |D_s|+r_B$. The [signed test](TrialShift/Charge.lean) uses $399|\operatorname{Re}D_n|+\sup_s|D_s|+2r_B+W\le 200C$. Only the error at the last coordinate has the large coefficient.

For the interval $[a,a+4C]$ the following simpler rule suffices. Bound the last sum in each $D_s$ in norm by $M$. Define

$$
 J=\left|x^P_0-x^Q_0+C/2+\sum_{j<K}m^Q_j\right|+\sum_{j<K}d^Q_j .
$$

Then [Drift](TrialShift/Drift.lean) and [Pilot](TrialShift/Pilot.lean) need just $200(J+M)+r_B\le98C$. The error at the first $K$ levels was charged once. At strict slack $200(J+M)<98C$, [Picard iteration](TrialShift/Picard.lean) from the deep centre makes the residual at most $400^{-j}$ times the initial residual. [Limit](TrialShift/Limit.lean) also obtains the domain test for all late iterates under the two geometric comparisons above. This uses the single-box reading radius of A for $t_B$.

There are two concrete ways to use the estimate.

1. [Link](TrialShift/Link.lean) allows a relation on the two state spaces at each level. It holds at the common fine input and is preserved by each paired reset at the specified coupling. Backward induction gives it on the two actual arrays, including the terminal step. For related states, [Telescope](TrialShift/Telescope.lean) charges at most $e_j$ for the absolute difference of the two gains **after** subtracting $z_{j+1}-z_j$. Thus $|z_s-z_0|+\sum_{j<s}e_j\le M$ for all $s$ suffices. [One_walk](TrialShift/Finite.lean) only asks for this on arbitrarily late deep iterates. The relation, potential and error sequence can depend on the chosen iterate. A bound on each isolated error without the prefix budget would not suffice.
2. [Reset](TrialShift/Reset.lean), [Stationary](TrialShift/Stationary.lean) and [Converge](TrialShift/Converge.lean) give an alternative when both centres start at the same $x_0$, $C=2K d_0$, $d_0\ge0$ and each stationary sum through $s$ differs from $-s d_0$ by at most $e$. If $B_0$ bounds all signed prefix differences of the two **corrections**, use $2e+\sum_{j<K}d^Q_j+B_0$ in place of $J+M$. The common linear part cancels. With the stated radius ratio and $r_B\le C$, the budget itself supplies centre and displacement room. Uniform bounded deviation from a linear centre is an **additional** hypothesis on this optional route. We do not infer it from the two-sided linear envelope on the centres or from a one-loop asymptotic.

Neither rule obtains a physical inter-box bound from contraction of the individual maps.

## 4. Restricting the interval without changing the observable

Assume the five conditions of [Inputs](TrialShift/Inputs.lean). The location of the point in the magnetic lower estimate can vary with the two grid indices. For this reason, simply shortening the interval would not justify keeping that estimate.

Apply the original analytic moment theorem to the **magnetic** normalized function $f$ using its own point and the same volume $V$. Its conclusion gives a uniform bound $B$ for the integral of $\exp(-\theta\log|f|/V)$ on the relevant real interval. Here $\theta>0$ and $B$ is finite. The magnetic integral is strictly positive by [#2528](../overlap_magnetic_vacuum_20261231/README.md), and the real normalizer is positive. On any subinterval of length $h>0$ there must be a point with

$$
 |f|\ge\exp[-V(B/h+1)/\theta].
$$

Indeed, otherwise the integral exceeds $B$ by the elementary bound $1+u\le e^u$. [Floor](TrialShift/Floor.lean) handles the extended nonnegative integral and [Strip](TrialShift/Strip.lean) restricts to $[a,a+4C]$. This transfer needs $C$ fixed and positive, independent of both indices. Both holomorphic upper bounds hold there without alteration. The twist and limiting energy sign restrict directly.

Write the retained periods as $(s+i)d$ and cutoffs as $t+N$. [Lane](TrialShift/Lane.lean) takes $s$ sufficiently large for the matching condition and $t$ sufficiently large for the starting period to have the simultaneous two-function lower bound of [#2545](../overlap_first_period_20261231/README.md) at every remaining cutoff. At a successor we require that simultaneous bound and the incoming match. Each row is good eventually. There need be no single $t$ that makes every row good throughout.

A site is kept only if it and every predecessor on its diagonal are good, with the initial row supplied at every cutoff. Otherwise move back one period step and raise the cutoff by $K$, repeating until the whole prefix is good. In particular a good site immediately above a failed predecessor is not kept. This is the [safe prefix rule](../overlap_first_period_20261231/FirstPeriod/Prefix.lean). For a matching pair, either the two selected sites agree, in which case take $y=x$, or they are consecutive and the incoming match is available. This is [live_shift](TrialShift/Bridge.lean). The two partition functions, the bare reading and the quotient always come from a **single site**. The lattice size in sites is unchanged. Volume at the selected site is no larger, which preserves both exponential estimates with nonnegative constants. At each fixed period these substitutions cease on a tail. Therefore every strictly increasing cutoff subsequence has the original limits, including the energy defined by the bare derivative.

[Ready](TrialShift/Ready.lean) now supplies the real selection theorem of [#2558](../overlap_real_slopes_20261231/README.md) on the completed data. [Select](TrialShift/Select.lean) first takes a sequence of periods. It then meets the countable full-measure conditions and obtains a common cutoff subsequence for the chosen coupling, with the permitted further thinning of periods. [Narrow](TrialShift/Narrow.lean) gives these conclusions for the original family. No claim of a cutoff subsequence uniform across couplings is needed. The estimate on the selected trajectory uses the original scalar at the actual retained indices.

## 5. Why the quantifiers matter

Suppose the family hypotheses are inhabited. Ask only for the match at $a+4C$, but require a common starting cutoff for all late periods. If this already fails there is nothing to change. Otherwise replace the parameter at the single cutoff $N=i+K$ of each original period $i$ by

$$
 \alpha(x)=a+(x-a)/4 .
$$

[The new family](TrialShift/Sparse.lean) evaluates the original lattice and bare coupling there. The spacing, periods and residual mass are unchanged. The real lower slope constant can be divided by four, and the upper bound can be enlarged to its nonnegative part. At fixed period all asymptotic conditions have exactly the same tail. The chart maps the complex disk into itself since $0\le a\le R/8$. [Disk](TrialShift/Disk.lean) composes the common scalar and both normalized partition functions with this same chart. The proof checks the defining finite integral identities. [Keep](TrialShift/Keep.lean) verifies the limiting sign on **every** increasing cutoff sequence. The new family satisfies all five hypotheses.

Now take $N=id$. The deeper box $(id,N+K)$ is changed and the shallower box $((i+1)d,N)$ is unchanged. A match at the upper target in the original family uses $y\ge a+3C$. A match in the modified family would use $\alpha(y')\le a+C$ in the original deeper box. The strict lower slope excludes simultaneous equality. This diagonal escapes every common cutoff threshold. Thus [the separation](TrialShift/Separate.lean) is within the original family and disk types, relative to the existence of the stated data. It makes no claim about preserving a physical choice of counterterms or a microscopic reset record across this change.
