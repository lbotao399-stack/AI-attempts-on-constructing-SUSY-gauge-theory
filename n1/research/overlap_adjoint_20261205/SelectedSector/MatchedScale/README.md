# Two real matching directions and one cutoff sequence

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), overlap-adjoint-20261205, adjoint overlap D01.2, Xu U1.U03 and U1.U05.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 30 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/62e70a68e9e66719ea66cbdd61b49848a9b33cf4) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2e8b463801fa28f43c1c69ae3d6160d039386ba3) · [Internal AI review](REVIEW.md).

## 1. The interval is nonempty

At period index $i$, depth $N$ and level $j$, [SharedMesh](SharedMesh.lean) uses the side $n_0 3^i L_1^j$ in sites and the width at distance $N-j$ from the top. The block ratio is $L_1=3^l$, $l>0$, and $n_0=32\cdot3^{j_0}$. The [signed endpoint estimates](StationaryData.lean) with gauge, thermal and comparison bounds $C_g,C_f,E$ give the stationary prefix bound

$$
\left|
\sum_{\substack{0\le j<s\\\text{stationary levels}}}
  \operatorname{increment}(i,N,j)+\frac{3s\log L_1}{\pi^2}
\right|\le 2C_g+2C_f+8E,\qquad 0\le s\le N .
$$

For the starting inverse coupling $x$, [original_window](LateWindow.lean) takes the number $K$ of extra steps first. With $r_0=x/(1+\log x)^{30}$, the original displacement radius $R=r_0/8$ and the coupling shift bound $C_1$, the resulting inequalities are

$$
\begin{aligned}
2C_g+2C_f+8E+2 &\le \frac{3K\log L_1}{\pi^2},\\
0<C_1&=\frac{3K\log L_1}{\pi^2}+2C_g+2C_f+8E+1
 <\frac{r_0}{100}<\frac R8 .
\end{aligned}
$$

They hold for every sufficiently large $x$ at fixed constants. The [level budgets](ScaleBudget.lean) use the original $C\exp(-(\log\log x_s)^2)$, where $C$ is the correction bound and $x_s=x+11s\log L_1/(3\pi^2)$. The proof still requires the [correction laws](TailAnalytic.lean), including on the complex trial boxes, for that same choice of inputs.

## 2. Match the actual states before comparing scalar offsets

[RawHistory.computes](RawHistory.lean) asks for a common microscopic initial state at the coupling with $2\kappa$ subtracted, and a [transition](PairedStep.lean) whenever the strictly finer trial equations hold. The wave is fixed by the vanishing leg and nonzero body. [Uniqueness](WaveOverlap.lean) compares the smaller disk inside the larger. The normalized gauge reading annihilates constants and the residual and has nonzero action response. [Backward induction](PairedSuffix.lean) gives equality of the realized shared states, including at depth zero [when the walk has no steps](StateEquality.lean).

On the real family $[0,R/8]$, [the inverse match](PhysicalShift.lean) from $i+lK,N$ to $i,N+K$ uses displacements $\delta,\delta'$ with $\delta\in[C_1,R/8]$ and $\delta'\in[\delta-C_1,\delta]$. Conversely, [the forward match](ForwardWindow.lean) sends every real $|y|\le R/8$ at $i,N+K$ to some $|t|\le R/4$ at $i+lK,N$. In both directions the side in sites and the bare coupling agree.

For the common holomorphic subtraction $W$, [PairedOffsets.read](PairedOffsets.lean) is required on the **whole real interval** $|t|\le R/4$, including negative displacements, the terminal level when $N\le K$, and $N=0$. It supplies the residual bound at the identity and the differences of consecutive offsets. With the error and cost entries of that hypothesis, [the price per physical volume](PhysicalVolume.lean) is

$$
\operatorname{price}=
(\operatorname{error}(0)+\operatorname{error}(K))n_0^4+
\frac{\displaystyle\sum_{\substack{0\le j<K\\\text{extra levels}}}
 \operatorname{cost}(j)(n_0L_1^j)^4}{(3^{lK})^4}.
$$

Write $F=e^{-W}\mathcal Z_A$ for the normalized antiperiodic integral. [SamePartition](SamePartition.lean) gives

$$
e^{-\operatorname{price}(3^{i+lK})^4}|F_{i,N+K}(y)|
 \le |F_{i+lK,N}(t)|.
$$

[Strip interpolation](StripReturn.lean) returns to $|t|\le R/8$. For the disk upper bound $e^{MV}$ in physical volume $V$, an upper bound $e^{-AV}$ on the central real interval and $M+A\ge0$ give the exponent $[M-(1-\log4/\log7)(M+A)]V$ on the doubled real interval. Since $4^4<7^3$, $3^{-4lK}<1-\log4/\log7$. The [first boxes](ThermalStart.lean) and [period induction](PeriodPoint.lean) therefore give one good point for every period and cutoff.

## 3. Exact remaining hypotheses

[StationaryData.estimates](FiveEstimates.lean) uses the partition bound on the complex disk, the asymptotic twist comparison, the magnetic first-box lower bound, energy growth and asymptotic nonnegativity at bounded deficit. [StationaryData.choose](MeasuredChoice.lean) uses the merged proofs of partition holomorphy, magnetic nonnegativity, the analytic moment estimate and family analysis. It obtains one common cutoff sequence **before** a countable family of almost-everywhere tests is supplied. Then one coupling and a subsequence of periods give **Choice**, **ExplicitLattice** and **VacuumLower** for the same real subtraction.

The signed stationary estimates, full regular and forced history, fitted correction laws and physically normalized scalar with the offset estimates still need a joint realization. Abstract transition data alone can be degenerate. The five estimates above are assumptions. There is no unconditional continuum or mass-gap assertion.

## 4. Sources and check

[November construction](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), manuscript blob **693327be07b624cd7c98344da10f6c6bab533fbb**, pp. 999–1000, (123.2), (123.5)–(123.6). The adjoint sources at the input commit are [Readings](../../overlap_occupied_readings_dec24.md), [Trajectory](../../overlap_occupied_trajectory_dec24.md), [Reset](../../overlap_occupied_reset_dec24.md), [Periods](../../overlap_division_periods_dec24.md) and [Vacuum energy](../../overlap_vacuum_energy_zero_dec26.md). The [import list](sources.tsv) and the [historical GoT manifest](../../../mass_gap_d01_residual_plus_transfer_20261230/inputs.py) pin the source graph. Use Lean 4.19.0, the [parent toolchain](../README.md) and full Git history. From the repository root run

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/MatchedScale
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -u -W error "$p/verify.py" --out /new/private/matched
~~~

The recorded run used the optional private **--seed** from [Representatives](../Representatives/README.md). It inherited 2,441 dependency objects after closure checks and rebuilt 34 more dependencies and all 34 local modules. All 119 individual reports agreed with the joint reports, SHA-256 **1034702cf67931595e0ef05cc70b6d597fad269a0afdf3719bee112e8b44343f**. The kernel replay covered 75,292 constants and accepted the historical GoT statement and all 119 named roots. The verifier requires trusted provenance for reused objects. A source check alone tests neither elaboration nor kernel acceptance.
