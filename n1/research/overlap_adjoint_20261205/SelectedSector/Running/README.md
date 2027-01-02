# The common fitted trajectory

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), overlap-adjoint-20261205, adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 30 December 2026 UTC.
Use the [common input](../README.md) at **59a75465aec1fb262a44fa7a10b1869b2fb19b73** and
[proposed Trajectory](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a5be76564d7d208788adb009d29442c76077a631/n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean#L20-L46).
[Diagonal.trajectory](FittedTrajectory.lean) constructs that type from the original fits and specified response estimates.

## 1. Which coefficient enters the fit

For [Stationary §4 (5)](../../overlap_occupied_stationary_dec24.md) and the two questions in
[review 1844](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2900721c59d84dc8b976e03dd9f5b1fcb7ca1c51/n1/research/overlap_occupied_claude_review_20261230/README.md),
use the periodic defining rows, the given color inner product and one matter anchor per gauge site.
Winding terms are excluded from the ordinary moment. Take one orientation $\mu<\nu$ per plane.
Let $m$ denote the ordinary diagonal moment on plane $01$.

* A signed permutation of determinant $+1$ sends $01$ to any prescribed plane. The sign of the plane occurs twice on the diagonal.
* For two different planes sharing an axis, flip an axis occurring once and the unused axis. The product of the four signs is $-1$ and the coefficient vanishes.
* For complementary planes the four axes give a permutation. Its sign is the product of the axis signs in a proper transformation. The coefficient therefore equals that sign times the $01,23$ coefficient.

[PlaneClassification](PlaneClassification.lean) proves this decomposition.
[OrientedPair](OrientedPair.lean) exhibits the surviving alternating tensor itself. It is $1$ on $01,23$, changes sign under every transposition and is invariant under proper signed permutations. With one orientation per plane and both orders of each pair retained, its quadratic pairing is the oriented coefficient of $F\wedge F$ with the color inner product. One reversal forces the $01,23$ coefficient to vanish. This concerns signed symmetry of the local array. A separate proof of vanishing would also suffice. There is no assertion about an integrated topological term.

The retained classical action is $\langle d_1B,\widetilde H_0 d_1B\rangle/2$ with $\widetilde H_0(0)=1$.
[StationaryMoment](StationaryMoment.lean) gives, simultaneously on all pairs of planes,

$$
\begin{aligned}
\text{zero remainder for proper symmetry}
&\iff m-u_f/2=0\quad\text{and the }01,23\text{ coefficient is zero},\\
\text{zero remainder including reversals}
&\iff u_f=2m.
\end{aligned}
$$

[MatchedRows](MatchedRows.lean) uses one diagonal test of the actual increment minus $u_g$, then supplies the full subtraction and thermal reading. The physical symmetries of the input array and the unit metric symbol are hypotheses. The periodic calculation determines the rows. The physical expectations retain their antiperiodic spin signs.

## 2. The bare endpoint

Write $N$ for the original depth in this section, $L_1$ for its fixed ratio, $n_0$ for the fixed reference and $3^i$ for the period. At level $j$ the side in sites is $n_j=3^i n_0L_1^j$.
For the fitted corrections $\Delta_j$, budgets $d_j$ and radii $r_j$ of [Trajectory §2](../../overlap_occupied_trajectory_dec24.md),
[FitBoundary](FitBoundary.lean) obtains

$$
\begin{aligned}
\beta_{\rm bare}
 &=x+\delta-2\kappa-
   \sum_{\substack{0\le j<N\\\mathrm{levels}}}(u_{g,j}+u_{f,j})
   +\operatorname{Re}\sum_{\substack{0\le j<N\\\mathrm{levels}}}\Delta_j,\\
\left|\operatorname{Re}\sum_{\substack{0\le j<N\\\mathrm{levels}}}\Delta_j\right|
 &\le\sum_{\substack{0\le j<N\\\mathrm{levels}}}d_j\le(r_N-r_0)/4 .
\end{aligned}
$$

In [Running (1)–(2)](../../overlap_occupied_running_dec24.md), the subtracted gauge response $H_j$ has absolute value at most $C_g$ near zero.
[GaugeEndpoints](GaugeEndpoints.lean) takes the restricted difference at cut $L_1^{N-j-1}d$ before sending $d$ to zero. Only $H_N(d)-H_0(L_1^Nd)$ remains. In [Screening (6)–(8)](../../overlap_occupied_screening_dec24.md), assume

$$
\left|J_j-\frac{2}{3\pi^2}\log n_j\right|\le C_f,\qquad
|J_j+u_{f,j}-J_{j+1}|\le E\frac{1+\log n_j}{n_j}.
$$

Since $1+\log n_j\le2\sqrt{n_j}$ and $(4/3)^{2j}\le 2^j\le n_j$,
[OneFieldError](OneFieldError.lean) bounds the sum of the mesh factors by $2/(1-3/4)=8$.
[OneFieldEndpoints](OneFieldEndpoints.lean) telescopes the signed response.
With $a^{-1}=n_0L_1^N$, [BareBoundary](BareBoundary.lean) gives

$$
\left|\beta_{\rm bare}-\frac{3}{\pi^2}\log(1/a)\right|
\le
\left|x+\delta-2\kappa-\frac{3}{\pi^2}\log n_0\right|
+2C_g+2C_f+8E+\frac{1}{4}
\left(\frac{x_N}{(1+\log x_N)^{30}}-r_0\right).
$$

Here $x_N=x+11N\log L_1/(3\pi^2)$ and $r_N\le x_N/(1+\log x_N)^{30}$.
The slope follows from $(11-2)/3=3$ and [LogMesh](LogMesh.lean). [BareLimit](BareLimit.lean) permits the bounds to hold eventually at each fixed period, with period-dependent constants.

## 3. A single choice for the residual mass

Use [Common §1](../../overlap_schedule_common_dec26.md),
[Start (1)](../../../mass_gap_d01_vanishing_sea_mass_20261229/start.md) and
[Limits §1](../../../mass_gap_d01_common_residual_trajectory_20261229/limits.md).
Now $N$ denotes increasing-schedule depth. On plateau $j$ starting at original and increasing depths $b,s$, after $n$ steps the depths are $b+k(j)n,s+n$. The ratio is $L=L_1^{k(j)}$. Put

$$
N=s+n,\quad v=\left\lceil\sqrt{\lceil N^{\theta}\rceil}\right\rceil,\quad
\rho=L^{-v},\quad m=a\rho,\quad 0<\theta<1 .
$$

[PlateauDecay](PlateauDecay.lean) uses $\log(1/a)\le C N$ for $n\ge1$ on this plateau. For every integer $r\ge0$,

$$
0<\rho\log(1/a)^r\le (C N)^r\exp[-(\log 2)N^{\theta/2}]\longrightarrow0 .
$$

[RecurringClass](RecurringClass.lean) and [PlateauChoice](PlateauChoice.lean) retain a cofinal residue in the original allowed set and then a recurring subresidue for the next entrance. The length can exceed any prescribed recovery delay. [CommonCutoffs](CommonCutoffs.lean) takes a cutoff before that entrance, with

$$
N^\theta\ge j,\qquad \rho\log(1/a)^r<1/(j+1)\quad (0\le r\le j).
$$

Thus both depths increase strictly and every fixed power works on the same sequence. No common lower bound for $\theta$ is required.
[MassCriterion](MassCriterion.lean) proves both implications at fixed period from the exact equality

$$
\frac{m}{a}\beta_{\rm bare}^r
=\rho\log(1/a)^r
\left(\frac{\beta_{\rm bare}}{\log(1/a)}\right)^r .
$$

The rightmost factor has a strictly positive limit. Ordinary $\rho\to0$ alone would give no rate for the other factor.

## 4. Scope and replay

[FittedTrajectory](FittedTrajectory.lean) preserves the geometry, spacing, mass and fitted coupling by definitional equality. Physical identification of the response arrays, construction of all regular and forced corrections for the common original fit, and correlation limits still require proof. The proposed trajectory type does not imply the proposed final theorem.

Run from the repository root with the [parent prerequisites](../README.md).

~~~sh
python3 -I -B -W error n1/research/overlap_adjoint_20261205/SelectedSector/Running/verify.py --sources-only
python3 -I -B -W error n1/research/overlap_adjoint_20261205/SelectedSector/Running/verify.py --stage /new/private/running
~~~

The verifier reads the three proposal dependencies from **a5be76564d7d208788adb009d29442c76077a631**, validates the parent roster and selects the transitive closure of the trajectory proof. Every local declaration is checked individually and jointly with all trajectory roots loaded.
