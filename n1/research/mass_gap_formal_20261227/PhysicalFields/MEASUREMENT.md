# Which stress tensor enters the Ward identity?

[Statement](README.md) · [Angular estimates](ANGULAR.md) · [Reproduction](REPLAY.md)

## Inverting the mixed block

Write $S$ for the Cartesian image of the symmetric mixed block with the coefficient $\kappa$ included. In the conventions of [Xu v2, Appendix B.1](https://arxiv.org/html/2612.20720v2#A2.SS1), the measurement to impose for every real compact test is

$$
  S_{ij}=T_{ij}-\tfrac13 g_{ij}\operatorname{tr}_g T,
  \qquad
  \operatorname{tr}_g T=T_{00}-T_{11}-T_{22}-T_{33}.
$$

Tracing gives $\operatorname{tr}_g S=-\operatorname{tr}_g T/3$ since $g^{ij}g_{ij}=4$. Thus $T=S-g\operatorname{tr}_g S$. Both composites are verified in [StressTrace](LocalBounds/StressTrace.lean#L37). A quick check is $T=cg$. Its measured block is $-cg/3$, which recovers $cg$.

The spinor metric [maps to](LocalBounds/StressTrace.lean#L62) $g/2$ under `D1.cart2`. With $S^\mathrm{sp}=$ `D1.fzTensor M κ 0`, the scalar multiplying that spinor metric is therefore

$$
 \chi=-2\operatorname{tr}_g S
 =-\big(S^\mathrm{sp}_{00,11}-S^\mathrm{sp}_{01,10}
        -S^\mathrm{sp}_{10,01}+S^\mathrm{sp}_{11,00}\big).
$$

[The coordinate calculation](LocalBounds/StressTrace.lean#L54) fixes the factor of two and the sign. [Transport through a linear test](LocalBounds/StressTrace.lean#L96) yields the stress component of `PhysicalHook.Primaries`. The axial measurement carries `Hook.sg j` independently. The [hook projection](LocalBounds/MeasuredGap.lean#L31) is insensitive to the metric term. That identity is used only after projection. The measured stress, its divergence and its Ward law all refer to $T$. The original [angular implication](LocalBounds/AngularGap.lean#L30) with uncorrected input remains a theorem with that hypothesis.

## Conservation and translations

The [multiplet relations](LocalBounds/StressRelations.lean), [current identities](LocalBounds/StressCurrent.lean) and [curl identities](LocalBounds/StressCurl.lean) give [the balance for the uncorrected block](LocalBounds/StressFlux.lean). The gradient of its trace cancels the derivative of the added metric term. [Spin conservation](LocalBounds/StressDivergence.lean#L43) and the [Cartesian conversion](LocalBounds/StressCartesian.lean) give the signed sum $\sum_i g_{ii}\partial_i T_{ji}=0$ in field coordinates. Applying a compact test and integrating by parts produces [`Hook.Conserved C.T`](LocalBounds/StressConserved.lean#L26). The sign of the distributional derivative is accounted for before summing.

[`physical_derivative`](LocalBounds/FieldDerivative.lean#L60) supplies the integration by parts needed here. It uses the translation action on the same compact field span and the multiplet derivative law. Conservation alone leaves the normalization of the generator open. [The entry](LocalBounds/MeasurementGap.lean#L24) still takes `C.StressLaw` for the measured $T$. In particular, a change $T\mapsto cT$ preserves conservation while changing the charge commutator.

## A common field readout

For each $x\in V$, require the entire map $f\mapsto x(f)$ on real compact tests to lie in the [finite complex span of label actions](LocalBounds/OriginRead.lean#L28). Coefficients may depend on $x$. They are chosen for all $f$ together. This does not require a finite-dimensional $V$ or a bounded unsmeared field on the Hilbert space.

* [A shrinking packet](LocalBounds/OriginForm.lean#L71) determines a unique bounded two-sided compression at every positive cutoff. Uniqueness gives [a linear readout](LocalBounds/OriginRead.lean#L60) independent of how an element of the span was written.
* [Differentiation](LocalBounds/OriginDerivative.lean) and [packet compatibility](LocalBounds/OriginSmears.lean) use this readout for all probes and the same physical translations. The [canonical extension](LocalBounds/RegularWeight.lean) uses weighted truncation to compare domain vectors and their images. Values of an arbitrary unrecovered form outside the finite bands are unnecessary.
* [Vector and quartic tests](LocalBounds/PacketTensor.lean) transfer the tensor transformations to finite bands. [The scalar comparison](LocalBounds/PacketScalar.lean) subtracts a vacuum matrix element with equal inner product, eliminating test-dependent scalar offsets. [The transverse row identity](LocalBounds/TransverseRow.lean) combines the mixed terms before [assigning weight two](LocalBounds/PrimitiveDegree.lean) to their sum. This step needs no separate weight for each row.

## Quantifier check

In [`from_smear_covariance`](LocalBounds/SmearRequests.lean#L31) the proof chooses the two charts and lists, at most six supplementary odd probes on one chart, and two finite sets for the vector and quartic tensor. There is no bound of six on the whole request. The response uses one rotation action, one value of $v$, one label map, one quartic tensor and one choice of the expansion and cutoff data for both lists. The extra samples require their stated test identities and parities. Both principal lists require the tensor expansion. Directional finiteness leaves the quantifiers over real tests, positive cutoffs, group elements and inward scales in force.

A realization still has to identify those data with a physical theory. No construction of the sector, proof of $\xi\ne0$ or microscopic collision matching is asserted here.
