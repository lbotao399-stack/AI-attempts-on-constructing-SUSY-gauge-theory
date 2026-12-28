# Radial estimates on the original products

[Statement](README.md) · [Angular projection](MARKED.md) · [Replay](REPLAY.md)

The [direct theorem](LocalBounds/RadialGap.lean#L24) and the [compact-test version](LocalBounds/RadialGap.lean#L62) replace the radial Wilson expansions by estimates on matrix elements. The [equivalence](LocalBounds/RadialLines.lean#L99) keeps the same field labels, angular measurements and finite-part prescription.

## The order of the estimates

Fix a physical ray and set $r=\exp(-t)$. In the [ordered products](LocalBounds/RawProduct.lean#L36) both sites at $\pm rw/2$ use the same shrinking time test with index $j$. Include the scalar shift when forming the full product $R(t,j)$. Let $P_k$ cut the external energy at $k+1$.

The [radial condition](LocalBounds/RadialTests.lean#L49) asks for a finite-dimensional complex subspace $S$ of sequences of bounded operators, constants $C\ge0$, $\delta>0$ and an integer $p\ge0$. For all sufficiently large $t$ choose $y\in S$. For each required $k$, each pair of vectors $u,v$ and each $\varepsilon>0$, eventually in $j$ one has

$$
\left|\langle P_k u,R(t,j)P_k v\rangle-\langle u,y_k v\rangle\right|
\le C e^{-\delta t}(1+k)^p\|u\|\|v\|+\varepsilon .
$$

The threshold in $j$ may depend on $t,k,u,v,\varepsilon$. The choice of $y$ precedes all of them except $t$. The [even term](LocalBounds/RadialLines.lean#L47) requires the same choice for every $k\ge0$. Each of the two offset terms uses only $k=0$, with its own space and decay rate. No regularity of the choice as a function of $t$ is required.

## Reconstruction

1. [Locality and ordered energy bounds](LocalBounds/RawWindows.lean#L68) control the actual limits on compact intervals of $t$. The [matrix-element criterion](LocalBounds/RadialTests.lean#L28) then gives an operator-norm estimate at each fixed energy.
2. [Summing the shell matrix](LocalBounds/IntegerTable.lean) and [isolating two shells](LocalBounds/IntegerShell.lean#L45) gives one operator with a polynomial energy weight. The [contraction](LocalBounds/GraphDamping.lean#L19) converts it to the graph norm of $1+H$. The [restoration formula](LocalBounds/IntegerDamping.lean#L53) holds at every cutoff.
3. [Measurability](LocalBounds/IntegerMeasurable.lean) follows by taking limits of finite sums. A [fixed projection](LocalBounds/WilsonWidth.lean#L42) onto the approximation space supplies locally integrable coefficients and an exponentially small remainder. [The resulting expansion](LocalBounds/IntegerWidth.lean#L39) has one restoration order.
4. [Conversely](LocalBounds/RadialWord.lean#L44), applying the band restoration maps to the finitely many coefficient vectors gives a common approximation space. The [unit-energy argument](LocalBounds/RadialWord.lean#L64) handles the offset terms.

This proves a change of hypotheses. It leaves the quantitative approximation on the physical products, the common angular comparison, the local chiral relation and the other continuum assumptions of the [entry theorem](LocalBounds/RadialGap.lean) to be established in the model.
