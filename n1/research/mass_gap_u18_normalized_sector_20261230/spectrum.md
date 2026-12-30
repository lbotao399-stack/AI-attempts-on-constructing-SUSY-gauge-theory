# The spectral comparison

[`canonical_h1`](CanonicalH1.lean) has the elaborated type of `XuGap.MultipletChart.gap_from_continuum`. [`h1_expansion`](CanonicalH1.lean) uses the original test spaces, pole bounds, Wilson identity, Euclidean rows and surface remainder terms to give [`Expansion`](Expansion.lean). In the other direction [`sector_input`](SectorInput.lean) gives this same intermediate proposition directly on the compact chart of a single `GoT.Ward.Model` $M$, from `SYM T` and `Matched M ξ w`.

## Identification on the component

- [`field_dagger`](PointDagger.lean) recovers the adjoint on point labels, including derivatives. [`exhausts`](PointDagger.lean) proves that the chart supplies the required labels.
- [`normalized`](Normalized.lean) uses the actual stress `fzStress M.F (2 * M.c)`. The stress identity has coefficient $\mathrm i(2\,M.c)$. Conservation follows from the point equations. For each fixed compact probe [`same_probe`](Normalized.lean) and the previously proved eventual equality identify its increasing-cutoff action with the translation generator. This gives `StressNormalization` on the original chart.
- Restrict the test index to compactly supported real Schwartz functions. [`compact_detects`](CompactDetection.lean) proves separation by these functions. [`compact_test` and `compact_all`](CompactChart.lean) give the original two real components on compact tests and a compact representative of every restricted index. The value used to totalize the function outside that domain is zero. There is no assertion of equality there. Point labels, charges, sector, vacuum and spectral measure stay fixed.
- [`compact_product`](CompactProduct.lean), [`compact_spacelike`](CompactSpacelike.lean) and [`compact_data`](CompactData.lean) transport the chiral product, spacelike controls and measured data. The same `M.s` and `M.one` occur in `Expansion`, with the nonzero expectation supplied by the matched reading.

## One common implication

[`Expansion.canonical`](Expansion.lean) derives `PhysicalCircles` by `GlueLemma.circles_of_spacelike`. [`CanonicalData.spectrum`](Canonical.lean) uses `XuGap.NativeSchwartz.gap_of_measured_circles`. For the joint spectral measure $J.\mu$ on the measured sector, with normalized vacuum $\Omega$, there is $e>0$ such that

$$
J.\mathrm{HP}(e)=0,\qquad
J.\mathrm{cut}(e)v=\langle\Omega,v\rangle\,\Omega,\qquad
\operatorname{range}J.\mathrm{cut}(e)=\mathbb C\Omega .
$$

For every $p$ in the joint support,

$$
p=0\quad\lor\quad
\bigl(0\le p.1\ \land\ e^2\le (p.1)^2-\|p.2\|^2\bigr).
$$

The energy and both chiral supercharges annihilate the vacuum. [`direct`](Direct.lean) transports the support to the same translation representation and uses equality of the closed cuts at $e$ and $0$ for `EnergyFloor`. [`MeasuredVacuum`](Registered.lean) also retains a nonzero odd local vector orthogonal to the vacuum. There is no common positive threshold asserted for the entire mixture.

The shared implication begins at `Expansion`. In particular the selected proof does not construct an `AmbientNet` and all the earlier Wilson input objects for the original H1 invocation. The separate tagged registry in [#2093](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2093) is outside this proof graph.
