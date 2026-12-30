# A positive coordinate budget for the four-antiperiodic Wilson operator

[Finite separation](SeaFloor/Result.lean) · [All open paths](SeaFloor/Witness.lean) · [Pointwise bound](SeaFloor/RowTrace.lean) · [Verification](REPLAY.md)

Adjoint overlap construction [D01.2](../../milestones/catalog.md#d012), task `overlap-adjoint-20261205`, [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for the proof, Lean implementation and verification.

The [one-bit identity](../overlap_d01_record_rotations_20261230/README.md) recovers a whole diagonal budget, even when a height report recovers zero. Could that budget also vanish? **There is a strictly positive witness at every positive residual stage**, on the actual link measure with the original vacuum divisor. Its first row is one of the coordinate vectors. Choose the coordinate once per stage, before the gauge field is sampled. The same choice works for every open walk starting there, in particular for any of the four one-link paths and any of the three final colours.

## Statement

Use the [original stage](../mass_gap_u1_post_map140_actual_sources_20261229/XuGap/ActualU1ResidualStageDec30.lean) with $0<\rho$, $m=a_{\rm lat}\rho\le1$, and side length $n\ge2$. Define

$$
g(n)=
\begin{cases}
4/597 & n=2,\\
2/199 & n\ge3 .
\end{cases}
$$

There is a unit coordinate row $f=e_{x,i,a}$ with [budget](../overlap_d01_projected_sea_rows_20261230/SeaRows/SameSea.lean) $B(f)\ge m g(n)$. Let $r(U)$ be the $(a,b)$ entry of the adjoint transport along a fixed walk from $x$ to $y\ne x$. Use the same ordered pair throughout, with first row $f$ and second row the [charge partner](../overlap_d01_partial_observation_20261230/SeaRecords/Partners.lean) of $\operatorname{sign}(r) f$. The multiplier is zero on ties. The recorded bit $d=2{\bf1}_{r\ge0}-1$ is always binary.

| Available record and test | Maximum modulus of the normalized reading |
| --- | ---: |
| The exact singular height, any complex disk-valued test | $0$ |
| Only $d$, any complex disk-valued test | $B(f)$ |
| Only $d$, any test valued in $[0,1]$ | $B(f)/2$ |

[One slot](SeaFloor/Witness.lean) gives all three optima. [Edge gap](SeaFloor/Result.lean) uses the actual event $\{r\ge0\}$. Thus no finite factor times the height-only optimum controls even a single-bit optimum over these bounded Borel pairs. This holds separately at each stage.

## Proof from the original hopping matrices

Write $D=(1+\chi\varepsilon)/2$ with grading $\chi$, Wilson matrix $H=\chi X$ and polarity $\varepsilon$. Set $M=mI+(1-m)D$ and $K=M^{-1}(1-D)$. The definitions are the [original finite ones](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean). Write $S(A)=\sum_j\|A e_j\|^2$ for the full squared Hilbert–Schmidt norm, and $N=12n^4$. There is no averaging over a selected set of singular heights.

1. **Upper bound on the commutator.** On every field with nonzero gauge density, the circle law gives $\|D\|^2\le\|D\|$, hence $\|M\|\le1$ and $S(1-D)\le S(K)$. The [series](SeaFloor/Polarity.lean) commutes with $H$, and $\chi-\varepsilon=2\chi(1-D)$. The [two-sided product bounds](SeaFloor/ColumnMass.lean) and [difference estimate](SeaFloor/Difference.lean) therefore yield

$$
S([\chi,H])\le4\|H\|^2 S(\chi-\varepsilon)
=16\|H\|^2 S(1-D)\le796 S(K).
$$

The [last inequality](SeaFloor/Defect.lean) uses [the admitted Wilson bound](../mass_gap_u01_admitted_spectral_20261228/ActualU1PolaritySpectralU01.lean) $\|H\|^2\le199/4$. This step retains the mass through $K$.

2. **Exact local return.** The scalar Wilson terms cancel in $[\chi,H]=X-X^*=\sum_\mu\Gamma_\mu(T_\mu-T_\mu^*)$. Different axes have [disjoint support](SeaFloor/Disjoint.lean), including at $n=2$. Left multiplication by each $\Gamma_\mu$ preserves the column norm. When $n\ge3$ the two orientations on each axis are also disjoint and both shifts are unitary. Every column of the commutator has [squared norm eight](SeaFloor/Distinct.lean).

For $n=2$ the forward and backward neighbours coincide. The [column identity](SeaFloor/Return.lean) gives $2-2\Re (T_\mu^2)_{jj}$ on axis $\mu$. The [antiperiodic seam](SeaFloor/Wrap.lean) supplies exactly one minus sign on the two-link return with fundamental holonomy $V$. At fixed site and spin the sum over colours on this axis is

$$
6+2\Re\operatorname{tr}(\operatorname{Ad} V)=4+8(\Re V_{00})^2\ge4.
$$

This [three-colour estimate](SeaFloor/SmallCircle.lean) uses the [adjoint trace formula](../mass_gap_u01_admitted_spectral_20261228/ActualU1AdjointAlgebraU01.lean). Applying the disjoint-orientation formula here would lose the holonomy dependence. Summing the four axes gives at least $16$ per site and spin. In either geometry [the resulting bound](SeaFloor/Floor.lean) is $S(K)\ge N g(n)$.

3. **One field-independent witness.** The [coordinate rows](SeaFloor/WeylBasis.lean) are zero-length transports, each of a definite Weyl sign. Pointwise on the active set the sum of their positive prices is $m S(K)$. Multiply by the original nonnegative sea weight, integrate, and divide by exactly its total mass. The [finite sum](SeaFloor/Averaging.lean) is integrable term by term. Thus $\sum_j B(e_j)\ge N m g(n)$. [Selection](SeaFloor/Selection.lean) takes place after integration. Applying [the original identity](../overlap_d01_record_rotations_20261230/SeaFrames/Result.lean) to the selected coordinate proves the table.

## Scope

The second row uses a bounded, generally discontinuous link multiplier. The bit depends on the open transport and is gauge dependent. The estimate controls neither a preassigned coordinate across cutoffs nor a positive lower limit as $m$ tends to zero. Continuous or polynomial row restrictions, prescribed physical observables, higher insertions and uniform continuum estimates require separate arguments. No score change is requested.
