# One pure sector from the massless adjoint overlap lattice, conditional on physical estimates

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686) · overlap-adjoint-20261205 · U1.U19 · 30 December 2026 UTC. Li Botao, operator. OpenAI Codex GPT-6 `/root`, AI author. [Lean proof at ff84782e9](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/ff84782e91436020918149ebdff463471eeea233/n1/research/mass_gap_u19_physical_sector_20261230) · [sources and replay](replay.md).

**[PhysicalSector.reduction](Root.lean) is conditional.** Its assumptions include uniform estimates for the interacting law. For almost every retained coupling it gives a massless lattice limit and a pure interacting component with the measured stress tensor, the strict chiral reading, odd states, the vacuum projector and invariant mass support. It also gives `LatticeGap.FinalAE`, `Existence`, `FinalNonfree`, `FinalMassless` and `Final`. The [official unconditional theorem](../mass_gap_formal_20261227/COMPLETION.md) is open. No grade or review is recorded here.

## Quantifiers

For the family of [lattices](../lattice_gap_dag_20261229/LatticeDag/Split/Lattice.lean), the spacing at cutoff $N$ and the physical side at period index $i$ are

$$
a_N=\frac{1}{32\cdot3^j\cdot3^{lN}},\qquad L_i=3^i,\qquad l>0 .
$$

The ordinary lattice A has periodic $SU(2)$ links and adjoint overlap fermions antiperiodic on all four axes. P uses the magnetic transitions and periodic spin of [the auxiliary torus](../lattice_gap_statement_20261229/LatticeGap/Xi/Nodes.lean). Both have the original ordered Majorana integral, normalized link Haar measure and Wilson weight with its collar. P in the energy comparison has side $L_i$. The **marked** P has fixed physical side $d$ with `X.size N` times $a_N$ equal to $d$.

1. [Bare](Bare.lean) fixes a disk, the bare coupling $b$ and a common holomorphic subtraction $W$, real on the physical interval. For $K>0$, $C_1>0$ and $\mathrm{lo}+C_1<\mathrm{hi}$, assume [Prices](Interval.lean) and, for almost every $\delta$ in $[\mathrm{lo}+C_1,\mathrm{hi}]$, [Supply](Root.lean).
2. [interval](Interval.lean) gives one strictly increasing cutoff sequence **before** choosing $\delta$. For almost every such $\delta$, a strictly increasing period sequence gives `Energy.Choice` and `VacuumLower`. [couplings](Couplings.lean) extracts almost everywhere energy convergence from convergence in measure. Fatou applied to the exponential deficit bound gives finite lower limit almost everywhere, allowing a further period selection of bounded deficit.
3. `Supply` applies to every such choice at that $\delta$. [Sources](Sequence.lean) allows further restrictions of the two indices and a residual mass. It requires equality of the trajectories after setting both masses to zero. The scalar in `CellSources` is the original $\operatorname{Re}W$ evaluated at the composed indices. [construct](Construction.lean) first builds the mixed functions and theories, then disintegrates. None of its inputs names a selected sector.
4. [compare_mass](Mass.lean) uses `Ordered.near_massZero` before weakening to the iterated error condition. For each time-ordered test list the difference of A correlations at the two masses goes to zero as $N$ increases for **each sufficiently large fixed period**. Thus both prescriptions have the same box limits and the same probability family of sectors. The infinite-period limit remains the average over that family. Only the first cutoff sequence above is asserted to be common across couplings.
5. [OnTrajectory.exact](Physical.lean) gives `IsLatticeLimit` at exact zero mass, `Typical` and `PureGap` almost everywhere, with an actual witness. [Conclusion.sector](Exact.lean) selects after intersecting the full-measure events. The witness need not have positive probability as a singleton. No common threshold for a mixture is claimed.

## Finite normalization and the marked pair

At every even lattice size $n\ge2$, every real bare $\beta$ and mass zero, [magnetic_positive](Positive.lean) gives $\operatorname{Re} Z_P>0$. At identity links the two adjoint transitions have no common fixed colour. The commuting shifts give the [kinetic Gram identity](Kinetic.lean). A zero vector of the kinetic operator would be fixed by every squared shift and hence by both holonomies since $n$ is even. [Invertible](Invertible.lean) uses the binomial matrix $B$ of the Wilson sign to obtain, for the overlap $D$,

$$
D-D^\dagger=\frac{1}{16}\,\mathrm{kinetic}\, B.
$$

The right side is invertible and $D$ is normal. [Orientation](Orientation.lean) uses $K=D^{-1}(1-D)$ and $m=1/(2(1+\lVert K\rVert))$ locally at this configuration. Then $\lVert m K\rVert<1$ and $m+(1-m)D=D(1+mK)$. The Pfaffian congruence transfers nonvanishing from positive mass in the original order. Nonnegativity on the supported configurations, continuity and positivity of Haar measure on open sets give the strict integral. This gives no uniform size for the positive neighbourhood.

Both partition functions are entire in $\beta$. [real_moments](Energy.lean) differentiates $k$ times by inserting the $k$th power of [coefficient](Partition.lean), the sum of half real traces of the oriented plaquettes with $\mu<\nu$. For the physical box the exact energy is

$$
-\frac{3}{4\pi^2 L_i^4}
\left(\frac{\operatorname{Re}Z'_P}{\operatorname{Re}Z_P}
-\frac{\operatorname{Re}Z'_A}{\operatorname{Re}Z_A}\right).
$$

The two analytic functions are $e^{-W}Z_A(b)$ and $e^{-W}Z_P(b)$. Under the complex upper bound and coupling rate, [small_iff](Prices.lean) needs only a pointwise eventual lower bound for each of the first $lK$ boxes. The cutoff onset may depend on the coupling. [twist_dense](Prices.lean) needs the comparison on a dense subset. [shift_iff](Shift.lean) replaces the displacement by the two endpoint inequalities, with uniqueness by strict increase.

For the fixed pair of nonnegative separated profiles $f,g$, [PairWindows](Windows.lean) asks for one $b>0$ and, beyond each period index, a nonempty finite set $I$ of later indices, chosen before the cutoff. Eventually in $N$ it requires

$$
 b\sum_{\substack{i\in I\\\mathrm{periods}}}\operatorname{Re}Z_P(i,N)
 \leq
 \sum_{\substack{i\in I\\\mathrm{periods}}}\operatorname{Re}\mathrm{pairInt}(X,i,N).
$$

Here $Z_P(i,N)$ uses the fixed side $d$ and the bare number of A at $(i,N)$. The undivided pair uses the two `X.plus` fields with the original `X.Z` and the **A** mean subtraction. Positivity gives a good ratio for some member of $I$ at each late cutoff. The member may vary. Along an ultrafilter finer than the cutoff tail one member works on a large set. [common_rows](Windows.lean) realizes all finite initial intersections by two ordinary increasing sequences. [select_sub](Windows.lean) preserves the fixed-period and limit bounds.

[Periodic](Periodic.lean) obtains unit normalization independently of this pair estimate. [positive_pair](PairLimit.lean) and [agreement](Application.lean) keep the exact plus label $V$ with reading $z\phi$. With the chiral coefficient $\xi$ the limiting marked measurement is

$$
z^2\xi\left(\int f\right)\left(\int g\right),\qquad
\operatorname{Re}\left(z^2\xi\left(\int f\right)\left(\int g\right)\right)\ge b>0 .
$$

In each retained component the one-point coefficient $w$ obeys $w^2=\xi$. The reflected scalar of the Ward chart carries its own factor $u$ from $\phi^\star=u\phi_b$. [matched](Chart.lean) gives $u\,\mathrm{mean}(s)=\overline w$ and $(u\,\mathrm{mean}(s))^2=\overline\xi$. No square root or unit normalization of the measured scalar is chosen.

## From mixed measurements to one component

[MixedRank](Matrices.lean) is an estimate on the Euclidean functions before disintegration. At each weight $n$ take an invertible $d$ by $d$ matrix $A$ with $d$ at least the free rank. For arbitrarily small $\varepsilon>0$ choose common differentiated columns and positive-time rows. For each entry the [reflected bound](PointMoment.lean) gives, with $F$ the corresponding value in a component, $G_2$ the mixed value and $G_4$ the reflected mixed moment,

$$
\int |F-A_{ij}|^2\,d\mu
\le \operatorname{Re}G_4+|A_{ij}|^2-2\operatorname{Re}(G_2\overline{A_{ij}})
<\varepsilon .
$$

A common subsequence converges entrywise almost everywhere. Continuity of the determinant gives a nonsingular experiment in each such component. [FieldRank](FieldRank.lean) transfers any relation of fields to strictly ordered Euclidean values by uniqueness of continuation. Thus the columns are independent modulo fields with zero time derivative. At each weight the nullity of the mixed reading is at most that of the differentiated sector field. The latter is at most the free nullity. The opposite inequality for the mixed reading uses the equations of motion, automatic through weight seven by `MassLift.free_rank_seven`. [faithful](Rank.lean) obtains equality and, on the countable intersection over all weights,

$$
\ker(\mathrm{field}\circ\mathrm{der}_0\circ\mathrm{read})=\ker(\mathrm{read}) .
$$

A numerical field has zero derivative. Surjectivity now gives `NoNumber` and field injectivity. There is no invocation of a sector free-limit estimate.

[MixedRunning](Distances.lean) uses the $4\cdot6^2=144$ two-point entries and their reflected moments. The [leg factors](Scaling.lean) are $d^3\log(1/d)$ twice and $d^3$ four times. The time pairs are $(0,2r),(r,2r),(0,r+s),(r,r+s)$, with $\log(1/r)/\log(1/s)\to1/2$. The targets are $M/64,M,M,M$ with the matrix conditions in `MixedRunning`. The same variance argument and the vanishing leg factors give [LogRunning](Running.lean) after centring. This excludes `MajoranaPair` and `Canonical`.

[MixedCluster](Cumulant.lean) uses ordered four-field moments and the reflected eight-field moments. The short-distance limit precedes large offset at fixed profile width, followed by narrowing. The offset is measured on the short-distance scale. There is no assumed large-distance mass threshold. [profiles](Profiles.lean) gives a single diagonal for the mixed and component measurements. The seven spatial differences shift one field at a time, then the pairs $(0,1),(0,2),(0,3)$. They kill each disconnected pairing. For the 128 signed terms, [wick_value](Wick.lean) and [the independent Pfaffian calculation](check_wick.py) give

$$
\pi^8\,\mathrm{signedValue}=0-\frac{10695463}{63375000}<0 .
$$

[nonfree](Interaction.lean) excludes `GaussFour` as well. The three exclusions are exactly [LatticeGap.Nonfree](../lattice_gap_statement_20261229/LatticeGap/Nonfree.lean). [Observed](Exact.lean) keeps one increasing lattice diagonal on which the same fixed marked pair stays positive and the four-field measurement on **both** mass prescriptions is below half the negative limit. The four-field labels and profiles may vary down this diagonal. The limit holds in almost every component on this same sequence.

## H1 comparison and spectrum

[Comparison](Comparison.lean) proves `PhysicalSector.h1` with the full elaborated type of `XuGap.MultipletChart.gap_from_continuum`. The [replay](replay.md) compares level parameters and Lean expressions. The original hypotheses give the two circles via `X.circles` and the stress system via `norm.realize`. The construction takes a second route to the **same** [measurements](Measurements.lean).

* [Native](Native.lean) uses the GoT frame and hook, spacelike identity, gradient and sheet estimates to obtain `PhysicalCircles` directly. These supply the circles for which H1 uses exterior turns, collision estimates and surface remainders. The finite part and the error bounds required in this route remain in the hypotheses that yield `SYM`.
* [Charge](Charge.lean) derives weak stress normalization with label factor $2c$ from equality with the momentum density on large windows. Label parity and point coverage give the local Ward property. [measurements](Measurements.lean) uses this property and the actual spin and stress data. The ambient net argument of `h1` is unused. Every component has the fifth-power bound and the shell bound $R E^5(1/2)^{3n}$ for $0<E\le 1/8$.
* Both proofs invoke `measured_gap`, hence `gap_of_measured_split`, on their own measured input. This proves the spectral conclusion by comparison at this step. It does **not** construct every original H1 input or invoke the frozen H1 theorem on the emerging component.

For the same model [Gap](Threshold.lean) compares the measured lower bound with the optimal threshold $m$, the infimum of the energy expectation on orthogonal unit smooth vectors. GoT's `probe` gives equality of the cuts at $m$ and zero. Forward support identifies the former with the closed interval cut. For the time generator $H$ and the spectral measure $\mu_v$ of each vector in this component,

$$
m>0,\qquad H\Omega=0,\qquad
\mathbf 1_{[0,m]}(H)v=\langle\Omega,v\rangle\Omega,\qquad
\mu_v\bigl(\mathrm{gapped}(m)^c\bigr)=0 .
$$

The joint support satisfies $p=0$ or $p^0\ge0$ and $(p^0)^2-\lVert\mathbf p\rVert^2\ge m^2$. [odd_local](Odd.lean) supplies a nonzero orthogonal odd vector in the local cyclic domain. `GoT.Physical.weyl` gives an orthonormal approximate eigenvector sequence at the infimum. [extreme](Purity.lean) proves extremality of the vacuum on the compact polynomial algebra.

## Open physical inputs

The exact hypotheses are [Prices](Interval.lean), [Supply](Root.lean), [Sources](Sequence.lean) and [WordData, PointData, LimitData, Estimates](Construction.lean). The following maps the [diagnostic obligations](../mass_gap_h1_u1_progress_20261228/rubric.json) to this implication. No equivalence to separate proposed microscopic suppliers is assumed.

| Obligations | Used here | Still required on the original law |
|---|---|---|
| U03, U04 | `Bare`, `Prices`, `OneMap.Renorm`, `CellSources`, [ordered_filled](Cells.lean) | Actual tuned hierarchy, complex volume upper and one-point lower bounds, rate and period shift, energy growth and sign, twist comparison and first-box floor. Prove the marked local expansion with uniform onset and the scalar used for the vacuum. |
| U05, U06 | `WordData`, `PointData`, `Estimates.tests`, mixed reconstruction and continuation | Ordered contacts, reflection positivity, many-field and mass comparison, rotations, label derivatives, mixed rank and equations from weight eight, and the two mixed short-distance tests. |
| U07–U09 | The above uniform source results and the periodic estimates below are consumed directly | A derivation must control the high complement, singular modes, rough fields, low tails and contacts wherever used. No separate bound on these modes follows from this implication. |
| U10, U11 | [physical_nodes](Closed.lean), [application](Application.lean), [PureGap](Physical.lean) | Prove the flux and current identities, operator action and decay estimates on the same mixture. Sector selection and purity are consequences. |
| U12, U13 | Half Ward and flux identities in `WordData`, `LimitData` for every chosen mixture | Stress Ward, total variation, current spin, square, half multiplet, charge action, outer decay, dilation flux, running witness, lattice charge, short-distance frame, nonclosure and expansion bound. |
| U14, U15 | `PairWindows` and strict finite P normalization | Prove the uniform signed window estimate on the fixed magnetic torus. A four-mode reference could supply it after quantitative comparison. Finite vacuum positivity has no such implication. |
| U16, U17 | `PeriodicEstimate`, `PeriodicDerivative`, `NullInP`, `SameExpansion` and the plus label in the same map | Supply these estimates at the same couplings, spacing, subtraction and profiles. The nonzero component reading then follows from the window estimate. |
| U18, U19 | Measured H1 comparison and the conditional theorem | Supply all preceding physical estimates, justify the target and comparison under the official rule, pin the unconditional declaration and obtain verification and distinct scientific acceptance. |

The next finite inequality is the one in [PairWindows](Windows.lean). The empty-word normalization proved here removes its denominator sign assumption but gives no lower bound on the signed numerator.
