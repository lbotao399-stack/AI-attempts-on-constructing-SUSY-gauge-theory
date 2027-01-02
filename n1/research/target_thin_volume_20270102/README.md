# The repeated-cell estimate for thin fields

The theorem [TargetThinVolume.estimate](TargetThinVolume/Root.lean) concerns the local squared reading required by [Schedule generation, Proposition 1 and (25)](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md#L337-L407). It gives an eventual bound with prefactor one for the **norm**. For dimension $w$, at most four thin labels and scale ratio $M_{0,q}$ the bound is

$$
\|D\|_{\mathrm{OS}}\le M_{0,q}^{-(w+1)+8/100}.
$$

The threshold is chosen before the polynomial $D$. The theorem uses a selected array, convergence and reflection laws, and a concrete [expansion](TargetThinVolume/Expanded.lean) of cutoff integrals on cofinally many periods. Each polynomial may have a different sequence of boards. The coefficients on a board are fixed before taking the cutoff limit at that period.

| Start here | What is proved |
|---|---|
| [Two](TargetThinVolume/Two.lean), [Four](TargetThinVolume/Four.lean), [Cover](TargetThinVolume/Cover.lean) | The exact two-label allocation test, the four-label orders for weight six and the cost of covering all slots. |
| [Rooted](TargetThinVolume/Rooted.lean), [Expansion](TargetThinVolume/Expansion.lean) | A bound on rooted weighted costs controls the normalized repeated product even for an infinite family of blocks. |
| [Chessboard](TargetThinVolume/Chessboard.lean), [Half](TargetThinVolume/Half.lean) | The reflected pair costs two cells. Periodic positivity supplies the required square inequalities for the specified placements. |
| [Numerator](TargetThinVolume/Numerator.lean), [Reading](TargetThinVolume/Reading.lean) | The raw numerator has the original vacuum divisor. The projected Gram sum has its cutoff limit first, then its period limit. |
| [Cell](TargetThinVolume/Cell.lean), [Root](TargetThinVolume/Root.lean) | Residual tests yield the [simultaneous comparison](../target_thin_quotient_20270102/TargetThinQuotient/Compare.lean) and the scale calculation absorbs every fixed cost. |

The physical construction still has to supply the array and its laws, the actual placements and weighted series, and the subtractions at the same readings. The free spanning and null-field statements used later in §8 are separate inputs. [Proof and assumptions](PROOF.md) and [replay instructions](RECEIPT.md) give the details. The joint import is [CheckThinVolume.lean](CheckThinVolume.lean).
