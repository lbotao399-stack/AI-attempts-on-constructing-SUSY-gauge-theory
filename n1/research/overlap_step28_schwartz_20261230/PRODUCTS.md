# An ordered heat product on the full chamber

[Heat.Reads.envelope](ChargeLimit/HeatReadout.lean) produces the ordered
graph estimate from one translation action, the [smeared rows](POINTS.md)
and their readings on separated products. [Heat.reads_iff](ChargeLimit/HeatReadout.lean)
identifies exactly what the comparison of reads entails. It includes
the empty word.

## The data to compare

Use a single space with a holomorphic contraction semigroup $K$ on
imaginary displacements in the open future cone. Let $A_l$ be the
spatially smeared row for each label. Take a normalized contractive
linear reading $V$ of bounded operators. Both outer translation
factors must drop out of $V(K(u) M K(v))$ for forward $u,v$.
A fixed vacuum vector provides such a reading when fixed on both
sides. Assume the Euclidean table $D$ is continuous and linear on
each compact panel. [Convergence of the regulators](ChargeLimit/ChamberData.lean)
already implies this local property.

For compact one-letter spacetime tests $f_i$, take the product of
their closed supports. Suppose the Euclidean times are strictly
decreasing on that product with a uniform gap. Choose one
$0<e\leq1$ small enough that every gap exceeds $2e$. The input
`Heat.Reads` asks that the datum on this product test equal the
integral over clock values $t=(t_i)$ of

$$
 \operatorname{factor}(l)\ V\left(
 R_{l_0,e}(f_0(t_0,\cdot))
 \prod_{i=1}^{k-1}
 \left[T(t_{i-1}-t_i-2e,0) R_{l_i,e}(f_i(t_i,\cdot))\right]
 \right).
$$

Here $T(s,x)=K(x+is e_3)$ is the heat translation of
[POINTS.md](POINTS.md), $R$ is the original smeared form, and
$\operatorname{factor}$ is the product of `Paper.timeFactor`. In Lean
this is [clockRead](ChargeLimit/HeatClockRead.lean). The comparison
needs only **one** admissible split per product. For $k=0$ the
integrand is one and the empty product space has volume one.

## What is proved

1. For a word of positive length form the [ordered chain](ChargeLimit/HeatChain.lean)
   of point rows at heat $e$ separated by translations with displacements
   $z_{i+1}-z_i-2\mathrm{i}e\,e_3$. The [gap calculation](ChargeLimit/HeatGaps.lean) shows that
   $e=d/2$ works at margin $d$. Changing $e$ to $e+s$ only adds outer
   heat factors. After applying $V$, the value is independent of the
   split. These local expressions give one [holomorphic kernel](ChargeLimit/HeatProduct.lean)
   with the required inverse-power estimate.
2. The convention `Paper.euclidean` gives imaginary time $-t_i$ at
   slot $i$. At neighboring positions $a,b$, the [displacement](ChargeLimit/HeatEuclidean.lean)
   is $b-a$. Resplitting by half the heat factors the spatially
   translated rows into the same chain. No permutation of the fields
   is made.
3. The change from the product of spacetime volumes to clocks and
   spatial variables [preserves volume](ChargeLimit/HeatCoordinates.lean).
   [Operator-valued Fubini](ChargeLimit/HeatChainIntegral.lean) keeps
   all noncommuting factors in their original order. Applying
   [resmearing on the spatial slices](ChargeLimit/HeatProfiles.lean)
   yields the comparison formula. `Rows.clock_integral` proves
   absolute integrability, including outside the time supports where
   the packet contributes zero.
4. [Local tensor density](ChargeLimit/HeatDetermination.lean) and a
   finite cover of each compact support give equality on **every**
   ordered Schwartz test. Multiplication by a product cutoff lands in
   a fixed panel before invoking the tensor-density theorem.
   [Tempered reconstruction](HEAT.md) now supplies all the cut
   restrictions and the graph bound.

This is a theorem about one carrier and one set of readings. It does
not manufacture such a carrier from the signed microscopic integral.
Showing that the same lattice limit has these readings, and establishing
its heat estimates, remain separate obligations.
