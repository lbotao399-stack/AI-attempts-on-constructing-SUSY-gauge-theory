# From finite field samples to the transfer estimates

This note records the extra hypotheses and the proof between the [angular entry](LocalBounds/AngularGap.lean#L30) and the [tensor entry](LocalBounds/TensorGap.lean#L32). It concerns the conditional mass-gap argument in [Xu v2](https://arxiv.org/abs/2612.20720v2), Appendices C–E, for the sector in the [main statement](README.md). Shaoyang Guo operated GPT-6.3 Astra for the formalization and checks. An independent reviewer must still examine applicability to the construction.

**Stress normalization.** This entry uses `PhysicalHook.Primaries M C encode (D1.fzTensor M κ 0)`. In particular it identifies the unadjusted symmetric mixed block with the stress used in the Ward law. [Xu v2, Appendix B.1](https://arxiv.org/html/2612.20720v2#A2.SS1) gives $S=T-g\,\mathrm{tr}_g(T)/3$ in four dimensions. The physical stress therefore has to be recovered as $T=S-g\,\mathrm{tr}_g(S)$. The [projection identity](../LocalBounds/Projection.lean#L1211) removes a metric term from the hook, but gives no corresponding invariance for the original stress law or divergence. The implication here is conditional on the stated identification. Applying it to the measured stress requires a separate trace correction.

## 1. Order of choices

Expand [`from_angular_samples`](LocalBounds/AngularRequests.lean#L36) before applying the theorem. The sector, real smears, packet, physical multiplet, current identities and spin action are fixed first. The conclusion has an existential prefix followed by an implication. It does not construct the physical data quantified in that implication.

* First choose two covered charts and their finite probe lists, one list of at most six probes on one of the two charts, and two finite subsets $S_J,S_B$ of the complex plane.
* Next supply the point rotations, the **same** $v,\xi$ with $v^2=\xi\ne0$, a single label map, the auxiliary spaces, the expansion data, the finite part, the evaluation maps and the two specified primitives. The quartic tensor also belongs to this part of the implication. In particular the finite sets cannot be selected after inspecting that tensor.
* For each original probe, supply a witness of the four [compact test identities](LocalBounds/CompactFields.lean#L37) together with the [tensor expansion](LocalBounds/TensorExpansion.lean#L44) of the site constructed from this witness, the four parities and the four point weights. Separate probes may have different witnesses. Both lists require the tensor expansion, including the list that previously needed only the coarse expansion. The point and integral pieces must use the indicated common readout. For example the inward $M(t)$ identity is required for every $t\ge0$ and every positive energy cut. The small-cut quantifiers later in that definition are different.
* The extra null probes ask only for a compact identity for the null field, odd parity and weight $3/2$. No additional Wilson expansion is requested for them. The sets $S_J,S_B$ carry no size bound of six. Each direction needs an even field with the specified weight and a compact identity for the corresponding extreme current or primitive component. The [primitive tensor identity](LocalBounds/PhysicalTensor.lean#L56) concerns every normalized rotation and compact test.

These hypotheses can be stronger than the ones of an earlier entry. In particular the reduction below cannot be applied to a coarse expansion lacking its tensor identifications.

## 2. Four single-field estimates

Write $A(e)$ for the bounded block of a point field with both exterior energies at most $e$. A [power estimate](LocalBounds/UnitPoint.lean) with exponent $\Delta$ means that some $C\ge0$ bounds $\|A(e)\|$ by $C e^\Delta$ for **every** $0<e\le1$. A [weight](LocalBounds/PointWeight.lean#L28) is a transformation law of the original point form on the common domain. In the given conventions its factor is $\exp(-j\log(e^{-1}))$. The two columns of numbers in the following table have different meanings.

| Label | Field | Parity | Assumed boost weight $j$ | Derived exponent $\Delta$ |
| --- | --- | --- | ---: | ---: |
| 0 | Centered scalar $\sigma$ | even | 0 | 2 |
| 1 | Null component $a$ | odd | $3/2$ | $5/2$ |
| 2 | Offset component, written $e_{\rm off}$ here | odd | $1/2$ | $5/2$ |
| 3 | Primitive $b$ | even | 2 | 3 |

**Odd null component.** On the unit band, [the box estimate](LocalBounds/PointBox.lean#L67) bounds each spatial box read by a constant times the square root of its volume. This uses the two adjoint columns of the actual time average and spacelike anticommutation. [Insertion of the box](LocalBounds/BoxInsert.lean) uses a plateau covering the tested support. [The boost](LocalBounds/PointBoost.lean) and [the column bounds](LocalBounds/BoxColumns.lean) give transverse sizes of order $e$ and longitudinal size of order one for a fixed low-frequency profile. Their square-root volume supplies one power of $e$. A [broad low pass](LocalBounds/LowAbsorb.lean#L57) absorbs the approximation error in half the norm of the original block. Thus [`odd_power`](LocalBounds/OddPower.lean#L44) gives $j+1$.

**Centered scalar.** The additional [vacuum identity](LocalBounds/ScalarCenter.lean#L29) uses one compact test of integral one. It identifies the same $v$ as in the expansion. The centering of each scalar label follows. For a nonzero transfer one uses the [six ray coordinates](LocalBounds/RaySpan.lean) and their sum of squares as the common denominator on a compact shell. [The actual charge identity](LocalBounds/ScalarAction.lean) and [the shell partition](LocalBounds/RayAnnulus.lean) yield a factor $e\rho$ on the derivative side. On the other side the charge costs $\sqrt e$ and the null field costs $e^{5/2}\rho^{3/2}$. Division gives [the scalar bound](LocalBounds/ScalarProfile.lean) $O(e^2\sqrt\rho)$. Dyadic summation alone would miss a zero-transfer part. [Spacelike averages](LocalBounds/MeanPoint.lean#L88) remove it using Hilbert cyclicity, locality and the zero vacuum value. [The annular argument](LocalBounds/AnnularOrder.lean) then gives the whole block.

**Offset component.** The [six samples](LocalBounds/SixSamples.lean) and linearity of [the power subspace](LocalBounds/ReadOrder.lean) recover the symmetric polarization. The alternating term comes from the anomaly relation in [OddPolar](LocalBounds/OddPolar.lean) and a [charge applied to the scalar](LocalBounds/ChargeOrder.lean). Its order is $2+1/2$. This extra identity matters since applying the direct odd estimate at weight $1/2$ would yield only $3/2$.

**Even primitive.** A fixed annulus admits [a finite family of directions](LocalBounds/AngularSamples.lean#L53) that simultaneously spans the tensor coordinates and provides local division away from each selected ray's zero set. [EvenProfile](LocalBounds/EvenProfile.lean) uses the two actual charge variations and [PatchDerivative](LocalBounds/PatchDerivative.lean). Positive weight forces zero vacuum value. The [angular order theorem](LocalBounds/AngularOrder.lean#L32) combines the local bounds and the zero-transfer argument before extension from extreme components to the whole tensor. Apply it to types $(1,1)$ and $(4,0)$ in the code's order of indices. This gives orders two for the current and three for the quartic primitive. In the mixed terms, one derivative of the current and one charge on the null component both have order three. [The two rows of the primitive](LocalBounds/PrimitiveVector.lean#L35) combine these contributions with the same quartic tensor.

## 3. From the four estimates to the old request

Let $r\ge1$, $0<u\le1$, $e=u/r$ and $0<\rho\le1$. Apply the actual inverse test of the given probe to each ordered product. In the table $W$ denotes this tested block. With constants allowed to depend on the fixed probe, [the six required estimates](../LocalBounds/Displace.lean#L469) have the following form.

| Ordered products | Uniform bound |
| --- | --- |
| $b\sigma,\ \sigma b,\ e_{\rm off} a,\ a e_{\rm off}$ | $r^5\|W\|\le C u^3\sqrt\rho$ |
| $a\sigma,\ \sigma a$ | $r^{9/2}\|W\|\le C u^{5/2}\rho^{3/2}$ |

Write $r=2^k z$ with $1\le z<2$. [The scaled sector](LocalBounds/UnitSector.lean), [motion](LocalBounds/UnitMotion.lean) and [single fields](LocalBounds/UnitPoint.lean) use the original common domain. Scaling by $s=2^k$ replaces the Hamiltonian by $sH$, the cut by $P(e/s)$ in the new units and the charges by $\sqrt{s}$ times their old values. The shifted time averages and [separated words](LocalBounds/ScaleWords.lean) have a common growth bound. There is no energy projection between the two factors. [The odd estimate](LocalBounds/ScaleOdd.lean) and [the even estimate](LocalBounds/ScaleEven.lean) then give the [two product inequalities](LocalBounds/ScaledPairs.lean#L75). [SitePowers](LocalBounds/SitePowers.lean#L70) reconciles the constants with the factors of $1/2$ in the old request.

The same [transfer request](LocalBounds/PhysicalSites.lean#L50) also asks for the two tested collision outputs, uniformly in $\rho$ for all sufficiently small positive $e$. The high output is bounded by $C e^{5/2}\rho^{3/2}$ from [its finite decomposition](LocalBounds/HighOperator.lean#L42). For the even output use [the localized primitive](LocalBounds/PrimitiveLocal.lean) and the two odd descendants. The [mixed charge bracket](LocalBounds/RayMixed.lean) and [normalized Fourier derivative](LocalBounds/BoxDerivative.lean) give [the bound](LocalBounds/EvenBox.lean#L91) $C e^3\sqrt\rho$. Shrinking the energy interval once and enlarging the common constant suffices for [all eight inequalities](LocalBounds/SixBounds.lean).

## 4. Entry points for review

Each row below gives an alternative sufficient set of inputs. Read its request definition to check the exact quantifiers.

| Entry | Additional quantitative inputs still required there |
| --- | --- |
| [Tensor](LocalBounds/TensorGap.lean#L32) | [Six ordered terms and both tested outputs](LocalBounds/TensorRequests.lean#L33) |
| [Boxes](LocalBounds/BoxGap.lean#L31) | [Six ordered terms](LocalBounds/BoxRequests.lean#L33) |
| [Powers](LocalBounds/PowerGap.lean#L32) | [Four single-field estimates](LocalBounds/PowerRequests.lean#L36) |
| [Even fields](LocalBounds/EvenGap.lean#L32) | [Scalar and primitive estimates](LocalBounds/EvenRequests.lean#L37) |
| [Primitive order](LocalBounds/ScalarGap.lean#L31) | [Primitive estimate](LocalBounds/ScalarRequests.lean#L36) |
| [Angular samples](LocalBounds/AngularGap.lean#L30) | [Field samples and covariance in place of those four estimates](LocalBounds/AngularRequests.lean#L36) |

In every row, the common physical assumptions and the specified collision data remain necessary for this route. The verification described in [REPLAY](REPLAY.md) checks these implications. A proof that the constructed theory satisfies the inputs would be a separate result.
