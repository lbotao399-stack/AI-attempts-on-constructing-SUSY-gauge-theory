# Local matching, a common suffix and two real readings of one lattice

The source is the [proof index of #2574](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2e97461b9f014df3bc7966fed8cb1117a76dcf6a/proofs), in particular [Limits](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2e97461b9f014df3bc7966fed8cb1117a76dcf6a/proofs/matter/limits.md) (I5), (I7), (1.1), (2.1), (2.2), (3.0) and [Energy](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2e97461b9f014df3bc7966fed8cb1117a76dcf6a/proofs/matter/energy.md) Lemma 1.1. In the target, adjacent schedules correspond to a batch of \(K\) extra levels. The target's \(k\) is the total period-index jump of that comparison. We use the literal grid equality \(n_{l,i+k,N}=n_{l+1,i,N+K}\). We do not infer that equality from growth of the periods.

## 1. The input of the finite solve

[Trajectory](TargetScheduleSuffix/Trajectory.lean) uses [the original dependent return](../native_referee_source_packet110_20261230/PaperStep13DependentLocalReturn.lean). Each step has its own coefficient space. The functions on that space return a coupling, a scalar, and a new state. Put
\[
 c_j=x-\sum_{a<j}m_a,\qquad
 \Delta_j(z,A)=z+m_j-\operatorname{read}_j(z,A).
\]
The local hypotheses include holomorphic startup, conjugation, preservation of the admitted sets of states, holomorphic restriction to admitted curves, and \(|\Delta_j|\le d_j\) there for \(|z-c_{j+1}|<3r_{j+1}\). These are inputs on individual steps, including their domains. Their validity for the interacting blocking map is a physical problem.

For any monotone reference list \(v\), set \(Z(v)=1+\log v\), \(r(v)=v/Z(v)^{30}\). Assume on the finite active range
\[
 0<\gamma\le v_{j+1}-v_j\le v_j,\qquad
 0\le d_j\le C(\log v_j)^{1/100}\exp[-(\log\log v_j)^2],
 \quad C\ge0.
\]
The Lean lists extend beyond the range with nonnegative \(d\) and monotone \(v\). The initial tests in [Delay](TargetScheduleSuffix/Delay.lean) are \(v_0>0,\ Z(v_0)\ge60,\ \log\log v_0\ge68\), and
\(400C\le\gamma\exp((\log\log v_0)^2/2)\).
The polynomial delay lemma of [packet 109](../native_referee_source_packet109_20261230/PaperStep13PolynomialDelay.lean) gives \(400d_j Z(v_{j+1})^{32}\le v_{j+1}-v_j\).

With \(x=v_j,y=v_{j+1}\), the derivative of \(r\) lies between \(1/(2Z(y)^{30})\) and \(1/Z(x)^{30}\) on \([x,y]\). Also
\[
 \frac{1}{Z(x)}-\frac{1}{Z(y)}\ \ge\ \frac{y-x}{yZ(y)^2}.
\]
Hence [LocalPrice](TargetScheduleSuffix/LocalPrice.lean) gives the two inequalities (1.1), including the reciprocal factor at the **next** radius. Summing to every prefix yields
\[
 \sum_{j<s}d_j\le(r_s-r_0)/4,\qquad
 \sum_{j<s} d_j/r_{j+1}\le1/400.
\]
[Explicit](TargetScheduleSuffix/Explicit.lean) produces a history from these assumptions without a separate global price certificate. [Large](TargetScheduleSuffix/Large.lean) proves eventual simultaneous room for the later comparison at any fixed constants.

## 2. Dependence on the displacement

The fit is the original `solved` at \(|z|\le r_0/8\). Its coordinates are \(c_s+z+\sum_{j<s}\Delta_j\), with the states recomputed on that trial. The bound above puts all these coordinates in their cells. Conjugating a solution at a real parameter gives another solution in the same box, so uniqueness gives reality. For \(D=\beta(z_2)-\beta(z_1)\), changing the parameter at a fixed trial adds a constant vector. Thus
\[
 \|D-(z_2-z_1){\bf 1}\|_\infty\le\|D\|_\infty/400
 \le |z_2-z_1|/399 .
\]
[Response](TargetScheduleSuffix/Response.lean) instantiates the contraction of the actual dependent fit. On the real interval this proves the claimed secants at **every** coordinate. In [Register](TargetScheduleSuffix/Register.lean) the fitted terminal coordinate equals the bare coupling plus \(2\kappa\) on the same grid. Subtraction cancels this fixed startup correction. This use of the response calculation extends the earlier finite [trajectory estimate](../mass_gap_u03_actual_overlap_fitted_trajectory_20261229/) to these dependent steps.

## 3. The domain of the longer solution

Let \(A\) have length \(N\) and \(B\) length \(K+N\). [Alignment](TargetScheduleSuffix/Alignment.lean) assumes the same initial \(x\), the same \(m\) on the suffix, \(r^B_0=r(x)\), and radii \(r(v_s),r(v_s+D)\) at corresponding positions, with \(v_0=x\). Write
\[
 D=\frac{11K}{3\pi^2}\log L,\quad \mu=\frac{3K}{\pi^2}\log L,\quad
 E=-\sum_{j<K}m^B_j,\quad |E-\mu|\le b.
\]
Only the last bound involves the one-loop input. Choose \(\mu\ge b+2\), \(H=C_1\ge\mu+b+1\) in that order. [Spacing](TargetScheduleSuffix/Spacing.lean) and [Collar](TargetScheduleSuffix/Collar.lean) use
\[
 4H\le r(x)/64,\quad r(x)/16+H+D/4\le r(x),\quad D\le 4Z(x)^{30}.
\]
The first \(K\) deviations cost at most \((r(x+D)-r(x))/4\le1\). Thus the longer solution gives \(G(t)=\Re\beta^B_K(t)-x\) with \(1\le G(t)-t\le H\). For \(0\le t\le r(x)/16\) its suffix is inside the short box because
\[
 |\beta^B_{K+s}(t)-c^A_s|
 \le t+\mu+b+(r(v_s+D)-r(x))/4
 \le t+\mu+b+D/4+(r(v_s)-r(x))/4\le r(v_s).
\]
In particular \(G(t)\) is admissible. These bounds precede any appeal to uniqueness.

## 4. Which histories may be identified

[Transport](TargetScheduleSuffix/Transport.lean) uses a relation between the two local states, indexed by the slot and its real input coupling. Startup at a common admitted terminal input must give related states. Given related states in their respective domains, if the long step reads a real outgoing coupling in both next cells, then the short step must read exactly that coupling and produce related states there. No assumption is made about trials outside the common real domain. The relation need not transport the two additive scalar readings.

Run reverse induction from the terminal slot of the long fit. The previous section puts every incoming and outgoing coupling in both cells. Each outgoing coupling is the next lower coordinate by the original matching equations. The local rule therefore gives all the short equations, with the short initial displacement \(G(t)\). [BackRead](TargetScheduleSuffix/BackRead.lean) and `identified` use uniqueness in the short box. The proof works for zero short steps, when only the terminal startup and initial coordinate remain. A physical application still has to establish this local rule for the actual densities, predictors and instructions. Equal side lengths alone would give no such rule.

The secant estimate at component \(K\) gives strict monotonicity and continuity. For \(\delta\in[\mathrm{lo}+H,\mathrm{hi}]\), \(\mathrm{lo}\ge0\) and \(\mathrm{hi}\le r(x)/64\), the endpoints \(\delta-H,\delta\) bracket the inverse. [Inverse](TargetScheduleSuffix/Inverse.lean) gives a unique preimage there. Its displacement is at least one, so it belongs to \([\delta-H,\delta-1]\) and remains in the original interval. [PairedSchedule](TargetScheduleSuffix/PairedSchedule.lean) uses the same startup correction at both terminal readings. Only **after** multiplying each compensated reading by its own \(e^u\) do [the two equalities](TargetScheduleSuffix/Vacua.lean) follow by substitution. No argument transports the limiting sign across different histories.

## 5. Weak coupling and the remaining estimates

The terminal coordinate is at least \(\Re c_N+\delta-r_N/4\). For schedule zero at each fixed period it suffices that \(r_N=r(v_N)\), \(v_N\to\infty\), \(\Re c_N\ge v_N/2-b\) eventually. [Loop](TargetScheduleSuffix/Loop.lean) derives this from the one-sided cumulative center estimate at a growing mesh, using \(3/\pi^2=(9/11)\,11/(3\pi^2)\). Alternatively, if the terminal trial cell is in the nonnegative half-plane, reading its point \(c_N-r_N\) gives \(\Re c_N\ge r_N\). A lower bound for \(r_N\) by the radius at the physical logarithmic scale then gives \(b_N\ge3r_N/4+\delta-2\kappa\) uniformly in the real interval.

[Assembly](TargetScheduleSuffix/Assembly.lean) places these facts alongside the remaining hypotheses. The common analytic scalar and bare vacuum functions, the uniform compensated bound, the twist comparison, the magnetic lower estimate and the sign test must concern **these same histories**. In particular, the last test still quantifies over every convergent cutoff subsequence specified by the target. This argument supplies no backward comparison of derivatives at unequal cutoffs and no infinite-volume exchange.
