# Derivatives on relative boxes and on the conserved plane

## From translation estimates to a smooth function

Fix $n+1$ slots and set $r=4n$. Coordinates in a box are written $x=(x_0,\ldots,x_n)$ with each $x_j$ a four-vector. Write $b(x)_j=x_{j+1}-x_0$. For $z\in\mathbb Z^r$ the relative displacement is $b_z(x)=z+b(x)$. The common translation drops out. The cutoff $\chi$ is smooth and compactly supported in one joint unit chart with a fixed positive boundary margin. Take the positive Fourier phase. For an ordered list of relative coordinate indices $l$ consider
\[
 W_l(p)=\sum_z T_z\left(\chi(x)\prod_{i\in l}(i_{\mathbb C} b_z(x)_i)
                 \exp(i_{\mathbb C}\,p\cdot b_z(x))\right),
 \qquad i_{\mathbb C}^2=-1 .
\]
The empty list gives the reduced transform. Neither the test order nor the constants below need to be uniform in $|l|$.

[`sector_prices`](TargetPlaneJets/Sector.lean) takes the full-box diameter estimate with exponent $k+r+1$. The scale $s_z=1+|z|_\infty$ is bounded by one plus the diameter. At each $k$ this yields a finite constant and order $m$ bounding $s_z^{k+r+1}|T_z f|$ by that constant times the joint size of $f$ at orders $0,m$. The coordinate split and support margin were chosen before $k$.

Here are the two regularity issues in this argument.

1. A fixed continuous functional acts on Schwartz tests. [`test_continuous`](TargetPlaneJets/Families.lean) proves continuity of a smooth parameter family in that topology from common compact support and continuity of spatial derivatives. Apply it to the cutoff times the oscillation, polynomial and smooth divided difference of the exponential. The identity $w\,{\tt expQuot}(w)=\exp(w)-1$ holds also at $w=0$, where the divided difference has value one. The exact increment is a linear evaluation on the displacement, with operator tending to the stated derivative. Thus [box differentiation](TargetPlaneJets/BoxDerivative.lean) inserts one factor $i_{\mathbb C} b_z(x)_j$ for coordinate $j$.
2. Differentiation must also pass through the box sum. Extract the constant phase $\exp(i_{\mathbb C}p\cdot z)$ of norm one and a factor $s_z^{|l|}$. What remains has parameters $(z/s_z,1/s_z,p)$ in a common compact set for bounded $p$. [`compact_price`](TargetPlaneJets/Normalize.lean) bounds its joint test size there. With $k=|l|$ the [resulting envelope](TargetPlaneJets/Uniform.lean) is $C_l s_z^{-(r+1)}$. The same argument with one extra index gives a summable operator bound for the first derivative. [`sum_derivative`](TargetPlaneJets/SumDerivative.lean) and induction prove smoothness and [the exact ordered entries](TargetPlaneJets/Read.lean). Summability is local in momentum, sufficient at every point.

## Incident assignments

Restore momentum zero's slot by assigning it minus the sum of the remaining momenta. For **any** map $f$ from input slots to output slots add the incoming four-vectors in each fiber. This includes empty fibers and mergers involving slot zero. [`merge_plane`](TargetPlaneJets/Diagonal.lean) proves that dropping the new zeroth entry and then restoring it recovers these sums. Pairing the sums with the output positions equals pairing the original momenta with the positions pulled back along $f$. [`actual_merged`](TargetPlaneJets/Incident.lean) gives the identical exponential on the translated box, including its cutoff.

[`jet`](TargetPlaneJets/Pullback.lean) takes derivatives at zero on the real ray $t\mapsto tp$, divides by factorials and sums orders below $\max(0,h+1)$. Along the ray, homogeneity gives $P(tp)=t^k P(p)$. The [Leibniz calculation](TargetPlaneJets/Leibniz.lean) at zero leaves only the $k$th derivative of the monomial. The binomial and factorials reduce its coefficient to $1/(j-k)!$ at order $j\ge k$. Summing proves the stated rule at every integer budget, also for sums of homogeneous terms by linearity.

For doubled input dimensions $\Delta_i$, replaced slots $A$, extra weight $\sigma$, output dimension $D$ and level offset $e$, the incidence input is
\[
 8+\sum_{i\in A}(\Delta_i-8)+\sigma = D+2k+4e.
\]
Adding $4\ell_i$ to the input weights gives output level $\sum_{i\in A}\ell_i+e$. The remaining slots contribute equally to both budgets. Subtracting $2k$ before integer division by two subtracts exactly $k$ afterwards, also for a negative odd dividend. [The level and budget lemmas](TargetPlaneJets/Weights.lean) and [the incidence theorem](TargetPlaneJets/Incident.lean) apply this arithmetic to the very same transform.
