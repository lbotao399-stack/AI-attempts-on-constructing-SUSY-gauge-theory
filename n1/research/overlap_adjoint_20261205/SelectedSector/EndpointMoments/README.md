# Endpoint plaquette moments for the five vacuum estimates

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · adjoint overlap D01.2, E14.2, U1.U03 and U1.U05.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 30 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/97ff76043f610c1a02e358ecce8832ceb2e1b8e8) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a1629ea1ed709da287c020d558fb3bf49f20eab1) · [Internal AI review](REVIEW.md).

## 1. A relative truncation estimate

For each cutoff $N$ and period $L$, the [two endpoint laws](PlaquetteLaw.lean) use the original product Haar measure, the massless ordered vacuum or lifted magnetic Berezin integral, and the same bare coupling $\beta_{\rm hi}$. On the support of either weight $w$, the [plaquette deficit](PlaquetteRange.lean) $X$ satisfies

$$
0\le X\le 6n^4/28800=n^4/4800 .
$$

Here $n$ is the lattice side. At displacement $t=\beta_{\rm hi}-\beta\ge0$ the [vacuum](EndpointLaw.lean) is $e^{-6n^4t}\int e^{tX}w$. For insertion degree $j=0,1$ the [truncation](PositiveSeries.lean) at order $K$ has error

$$
\begin{aligned}
0 &\le
\int e^{tX}X^j w-
\sum_{\substack{0\le k<K\\\text{Taylor terms}}}
\frac{t^k}{k!}\int X^{k+j}w\\
&\le 2^{-K}\int e^{2tX}X^j w
\le 2^{-K}e^{tn^4/4800}\int e^{tX}X^j w .
\end{aligned}
$$

[Choose $K$](EnergyApproximation.lean) so the last relative factor at $\beta_{\rm lo}$ is at most $1/((N+2)(1+n^4/4800))$. The two positive vacuum denominators can be arbitrarily small. The [quotient estimate](MeanPrecision.lean) gives an error at most $1/(N+2)$ in each mean. For magnetic minus ordinary means the energy error is

$$
\left|\operatorname{momentEnergy}-e\right|
\le \frac{3}{4\pi^2L^4}\frac{2}{N+2}.
$$

## 2. Equivalence for the entire family

[Theorem moments_iff](MomentTests.lean) assumes **Formulas**, **CouplingRate**, $L^4\ge1$ and the indicated disk lists. It equates the five original estimates with the following joint tests.

1. [Disk](FiniteDisk.lean). One $M$ bounds both compensated complex polynomials by $e^{ML^4}$ on every supplied list. The complex tail and finite covering each cost one unit. For $V=L^4\ge1$, $e^{MV}+2\le e^{(\max(M,0)+2)V}$.
2. [Twist](GridVacua.lean). For each period and $\varepsilon>0$, eventually the magnetic compensated sum is at most the ordinary sum plus $\varepsilon$ at every [mesh point](SamplingGrid.lean) $\delta_{\rm lo}+j/(N+2)$ in the coupling interval.
3. [First periods](GridVacua.lean). At each prescribed period one positive lower bound holds eventually on the whole magnetic mesh.
4. [Growth](EnergyWindows.lean). For each $\eta>0$ there is $C>0$ such that at every period and ceiling $K$ the tested absolute energy is at most $Ce^{\eta K}$.
5. [Sign](EnergyWindows.lean). For every ceiling $K$ and $\varepsilon>0$ all sufficiently large periods have tested energy at least $-\varepsilon$.

In 4 and 5 the [windows](TestWindow.lean) require, for every resolution $q$, all sufficiently large cutoffs. Keep mesh points at least $1/(q+2)$ from the two ends, with ordinary compensated sum at least $e^{-L^4 K}$ and magnetic compensated sum at least $1/(q+2)$. [Simultaneous extraction](PhysicalMontel.lean) retains both partition functions and the bare derivative. The forward implication uses slack in the open bounds. The reverse implication tests closed bounds with a strictly larger ceiling before removing the slack.

[StationaryData.moment_choice](MomentChoice.lean) selects the lists before testing. It retains the fitted trajectory, original common history, offset and holomorphy estimates, and a per-lattice lower bound on $\operatorname{Re}W$ throughout the open disk. The same cutoff precedes the countable almost-everywhere conditions, the single coupling and the thinned periods. The five **uniform** tests and the physical construction of that history remain open. The lists are finite separately at each lattice. Their existence gives no effective quadrature for the original Haar integrals.

## 3. Evidence

[Original vacuum estimates](../../overlap_vacuum_energy_zero_dec26.md) · [strict magnetic positivity](../MagneticFloor/README.md) · [source roster](sources.tsv). The [first proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/6a29d2a0dea6972ab134d5bf40067acb7f02d12b) is unchanged by the dependency correction at the reviewed pin.

From the repository root use full Git history and the [parent toolchain](../README.md) with Lean 4.19.0.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/EndpointMoments
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -u -W error "$p/verify.py" --out /new/private/EndpointMoments
~~~

The author rebuilt all 31 local modules at the corrected pin with Lean 4.19.0, `-j1 --trust=0 -DwarningAsError=true`. The private dependency stage supplied 2,521 source-checked objects. The 169 individual and joint reports agree, SHA-256 `f30d3743c6c4cf704c9d2155cdef2e82eabfb5259ed3b0dac57cbd8ca1065d90`. Kernel driver `c34a48585569aa05b75f753867bd4371853c7eb13b09faa94bbbd7171a80783f` checked 2,553 project modules, 10,497 including libraries, and 75,637 constants. It accepted all 169 roots and the historical conditional GoT statement with `propext`, `Classical.choice` and `Quot.sound`.
