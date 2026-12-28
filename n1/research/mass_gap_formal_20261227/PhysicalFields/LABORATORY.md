# Short-distance data on physical rays

[Statement](README.md) · [Currents](CURRENTS.md) · [Measurement conventions](MEASUREMENT.md) · [Reproduction](REPLAY.md)

[`gap_from_laboratory`](LocalBounds/LaboratoryGap.lean#L25) gives the same spectral conclusion as [`gap_from_sampled_currents`](LocalBounds/SampledGap.lean#L23). The two proofs use different short-distance inputs. The laboratory route lets the angular space and finite part depend on the spatial direction. It needs only a vanishing error at each fixed low-energy cut for the scalar product. It still needs a restored radial word at **every** positive cut.

## What must be fixed together

In [`laboratoryLines`](LocalBounds/LaboratoryLines.lean#L35), fix a unit spatial direction $w$. Choose one angular expansion, dotted decomposition, separating tests, unit gradient $K$, finite part and restoration power for $N$. Keep those choices for all allowed spinors $z$ over $w$. The [high components](LocalBounds/SlotHigh.lean#L91) come from covariant dotted tensor images of the nonzero components of $K.v$. The [statistics condition](LocalBounds/CenterGrade.lean#L32) concerns the compact test action. [A sufficient condition](LocalBounds/CenterGrade.lean#L74) identifies the central spin action with grading on the common domain.

For each orthogonal frame, [`laboratoryExpansion`](LocalBounds/LaboratoryExpansion.lean#L53) uses the same measured labels and time-line sites. It asks for a collision descent, angular motion, a compatible rotation shell, field and axis identifications, angular symmetry and a Wilson word for $M$. The collision unit is the sampled unit and the scalar is $v^2$. A different radial restoration power for $M$ is allowed. These witnesses are fixed before the energy cut and logarithmic distance vary.

## How to check a proposed expansion

The sites are at $\pm \exp(-t)w/2$. The scalar used in a full product includes the vacuum term $v\,1$. The three tests below have different quantifiers.

| Term | Cuts | Required comparison | Use in the proof |
| --- | --- | --- | --- |
| $U$ | Each fixed $0<e\le 1$ | The operator norm of the difference between the inward product and the readout of its local expansion tends to zero as $t\to\infty$. | [The finite part](LocalBounds/RayLimit.lean#L21) identifies the initial value at that cut. The convergence rate can depend on $e$. |
| $N$ | $0<e\le 1$ | At each $t\ge 0$, match the time-window limits on two basis spinors to the restored gradient field. | [Linearity before taking limits](LocalBounds/OffsetBasis.lean#L69) and [uniqueness of the limit](LocalBounds/OffsetLimit.lean) give the value for each requested spinor. The two basis spinors need not be orthogonal to $w$. |
| $M$ | All $e>0$ | At each $t\ge 0$, the restored Wilson field equals the actual inward product. | [Localization](LocalBounds/SplitLocal.lean#L43) uses all positive cuts to approximate the integrated even term. Matching only low cuts would leave this step open. |

[Restoration](LocalBounds/RestoreBand.lean#L53) multiplies on both sides by $(1+H)^m P_e$ and costs at most $(1+e)^{2m}$. The order comes from the corresponding word. [The collision calculation](LocalBounds/SplitCollision.lean) combines the point, angular and radial terms after applying the respective maps. [The physical segment identity](LocalBounds/SplitStart.lean) then fixes the starting value. The even output is the measured sum of the point and angular primitives plus the restored radial integral. The odd output reads the higher part of the dotted decomposition.

[The choice lemma](LocalBounds/LaboratoryLines.lean#L62) fixes one gradient per $w$ and one pair of outputs per $(z,w)$. [The estimates](LocalBounds/LaboratoryBounds.lean#L49) and [the two probe lists](LocalBounds/LaboratoryFinish.lean) use those same functions, including at repeated frames. [The stress argument](LocalBounds/LaboratoryMetric.lean#L37) uses the measured tensor with its metric correction. [The more general entry](LocalBounds/CurrentLaboratory.lean#L25) permits extra generators with explicit compact variation and rotation laws.

## Starting from matrix elements

[`gap_from_matrix_elements`](LocalBounds/MatrixGap.lean#L25) starts before the outside energy projections. For the four sampled labels, [the ordered words](LocalBounds/RawProduct.lean#L31) put the first factor at $rw$ and the second at $-rw$ with $r=\exp(-t)/2$. Both use the same time-window index $k$. Writing $B_j$ for product $j$ in that file, the inputs use
$$
 U=B_4+B_5,\qquad N=r(B_6-B_7),\qquad M=r(B_0-B_1+B_2+B_3).
$$
There is no projection between the two fields. [Locality and the separated-product estimates](LocalBounds/AllBlocks.lean) give the required Cauchy sequences at every fixed positive cut.

* For $U$, [`commonTail`](LocalBounds/RayForms.lean#L51) supplies an order $n$ and an eventually nonnegative $b(t)$ tending to zero. For all sufficiently large $t$, all smooth vectors $u,v$ and all $\epsilon>0$, the [matrix error](LocalBounds/MatrixTail.lean#L48) is eventually at most
  $$
  b(t)\|(1+H)^n u\|\|(1+H)^n v\|+\epsilon .
  $$
  The threshold for $k$ can depend on $t,u,v,\epsilon$. Take the existing cut limit at fixed vectors first. On a fixed band the bound becomes $b(t)(1+e)^{2n}\|u\|\|v\|$. Taking the operator norm now and then sending $t$ to infinity yields the stated cutwise error. This hypothesis on the full domain may be stronger than the cutwise condition.
* For each radial field $W=M,N$ and each fixed $t\ge0$, [`radialForms`](LocalBounds/RayForms.lean#L46) matches the $k$-limit of the original matrix element to $\langle(1+H)^n u,B(t)(1+H)^n v\rangle$. [The restoration formula](LocalBounds/RestoredMatrix.lean) applies this to two cut vectors. The order for $M$ may depend on the ray. Both basis comparisons for $N$ share the order fixed with $w$.
* [`matrix_laboratory`](LocalBounds/MatrixLines.lean#L75) combines these comparisons with the [ordered limits](LocalBounds/RawLimits.lean) and the same compact sample map. It supplies all three entries of the table above. The physical collision and angular data in [`matrixRay`](LocalBounds/MatrixLines.lean#L44) remain hypotheses.

## Relation to the spin-multiplet argument

[PR 1153](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1153) motivates the fixed-cut error condition, the two basis directions and independent restoration powers. The proof here uses the archived imports in [the replay](REPLAY.md). Applying it to that construction still requires identifying the compact tests, common domain, labels, coordinate and sign conventions, ordered products, and restored Wilson fields. The fixed-cut error condition alone gives no exact common-space identity for $U$.

The implication retains the continuum field hypotheses, the spin and charge laws, ordinary Ward normalization, a nonzero vacuum value and the microscopic expansion data. Neither realization in a specific model nor a change to the completion status follows from the kernel check.
