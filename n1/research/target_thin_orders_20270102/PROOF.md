# Absolute words and low coefficients at a common cutoff

The quantities in the [statement](README.md) are those of the original centered deformation, including the \(1-D\) term. In this proof \(j\) always denotes an ordinary coefficient order. In particular no derivative factorial is included. The new step is to bound an arbitrary word by a **fixed** initial segment of the polynomial, even when its degree is very large and the field has zero modes.

## 1. A choice of mass made before integration

At a regular field let \(p\) be the original point polynomial for \(D_t=D+t(1-D)\), normalized by the pure mass integral. Write \(c_j=[t^j]p\), identifying real coefficients with their real parts and extending the list by zero. From the [one-mass word inequality](../target_thin_pressure_20270102/TargetThinPressure/Native.lean),
\[
 A t^k\le p(t),\qquad 0<t\le1,\qquad
 A=\frac{|G(CD;P)|}{|\mathrm{massIntegral}_N|},\quad k=\lfloor |P|/2\rfloor .
\]
Here \(G\) is the unnormalized ordered Berezin reading. The denominator is a fixed, nonzero orientation factor even if \(p(0)=0\).

The coefficients satisfy the three inequalities in [Shape](TargetThinOrders/Shape.lean),
\[
 c_j\ge0,\quad c_jc_{j+1}=0,\qquad
 c_i c_{j+2}\le c_{i+2}c_j\quad (i\le j).                 \tag{1}
\]
Here and below these assertions concern one field at a time. The [degree induction](TargetThinOrders/Form.lean) uses the original imaginary-root and positive real-axis results. A zero root gives a shift \(c_i\mapsto c_{i-1}\), with negative indices interpreted as zero. A nonzero root and its conjugate give \(c_i\mapsto c_{i-2}+a c_i\), \(a>0\). The remaining polynomial still has the two required properties, by [factor_shape](TargetThinOrders/Factors.lean).

For the quadratic operation expand the difference in the last inequality of (1). The constant and quadratic terms have the desired sign directly. The mixed term needs
\(c_{i-2}c_{j+2}\le c_{i+2}c_{j-2}\).
Two inward moves suffice for \(j\ge i+2\). The terms agree for \(i=j\). For \(j=i+1\) the first move is bounded by a product of adjacent coefficients and hence vanishes. A zero at the left boundary only helps. The product \(c_i c_{i+3}\) vanishes by the same adjacent argument. This proves preservation of the adjacent zeros as well. See [Quadratic](TargetThinOrders/Quadratic.lean) and [Preserve](TargetThinOrders/Preserve.lean).

Put \(H=\sum_{j=0}^{k+1}c_j\). Choose \(t\) by [Balance](TargetThinOrders/Balance.lean) as the maximum of \(0\) and the following numbers for \(i<k\).

* Use \(0\) when \(c_i=0\).
* Use \(1\) when \(c_i>0\) and \(c_i\ge2c_{i+2}\).
* In the remaining case use \(\sqrt{c_i/(2c_{i+2})}\).

If \(t=0\), all coefficients below order \(k\) vanish. Divide the original inequality by the \(k\)-th power of a positive variable and let that variable decrease to zero. This gives \(A\le c_k\), including \(k=0\), as proved in [Vanish](TargetThinOrders/Vanish.lean).
For \(t>0\), put \(b_i=c_i t^i\). The array \(b\) also satisfies (1). There is some \(i<k\) with \(b_i>0\) and \(2b_{i+2}\le b_i\). Apply (1) to this \(i\) and any \(j\ge k\), then cancel \(b_i\), obtaining \(2b_{j+2}\le b_j\). Summing the two geometric estimates gives
\[
 \sum_{j\ge k} b_j\le 2(b_k+b_{k+1})\le2Ht^k .
\]
For \(t<1\) the choice by a maximum gives \(b_i\le2b_{i+2}\) for every \(i<k\). Downward summation yields
\(\sum_{i=0}^{k+1} b_i\le (2^{k+1}-1)(b_k+b_{k+1})\).
For \(t=1\) the low sum is at most \(H\) directly. Allowing \(2^{k+1}Ht^k\) for the part below \(k\) covers both cases. Hence
\[
 A\le (2^{k+1}+2)H.                                      \tag{2}
\]
All sums in [TwoTails](TargetThinOrders/TwoTails.lean), [Estimates](TargetThinOrders/Estimates.lean) and [Bound](TargetThinOrders/Bound.lean) are finite. One can pad with zeros to any required length. No constant in (2) depends on the degree. The choice of mass has disappeared from [native_head](TargetThinOrders/Point.lean) before any integration, so even a measurable selection theorem is unnecessary.

The last adjacent order in (2) has a purpose. For \(k=1\), consider \(p(x)=(u^2+x^2)/(1+u^2)\), \(0<u<1\). The largest \(A\) with \(Ax\le p(x)\) on the unit interval is \(2u/(1+u^2)\), attained at \(x=u\). The sum of coefficients through order one is only \(u^2/(1+u^2)\). Thus an order-one truncation cannot work uniformly under the scalar polynomial hypotheses alone.

## 2. Passing to the actual centered reading

Use the same opposite seam and the Wilson density of the original cutoff. At zero Wilson weight the density vanishes. Else the cutoff gives a regular field. [Density](TargetThinOrders/Density.lean) multiplies (2) by the absolute Wilson factor and restores the pure mass factor term by term. The original positivity and normalization identify the integral of the absolute coefficient density with the modulus of the integrated coefficient. The normalized coefficients have one phase convention throughout. The [integrated bound](TargetThinOrders/Variation.lean) for a raw word of length \(r\) is therefore
\[
 (2^{\lfloor r/2\rfloor+1}+2)|Z_N|
    \sum_{j\le\lfloor r/2\rfloor+1}|[t^j]R_N|.
\]
This uses the coefficient identities up to the cardinality of the component set.

To center the coordinates, keep an arbitrary raw prefix and expand one centered component at a time. The term of the same length appends its raw component to the prefix. The only possible shorter term deletes the partner of the component from the centered tail. On a list without repetitions that delete can cost at most one more copy of the bound, and there are at most \(\lfloor r/2\rfloor\) completed pairs. [Reverse](TargetThinOrders/Reverse.lean) proves this estimate for the integrated absolute quantities. Repeated centered components give zero. Otherwise \(r\) is at most the cardinality of the component set, and \(\lfloor r/2\rfloor+1\) also fits because this set has at least two elements. [Centered](TargetThinOrders/Centered.lean) takes the monotone bound up to \(q\) only after the actual length has been checked. Thus the final estimate applies even for \(q\) larger than the component count.
## 3. Recovering the scalar coefficient from centered readings

Use the spin order of `Paper.pairs`, including the reversal on the second chirality. For a line \(q\) let \(i,j\) be its false and true components. Then \(C_{ij}=1\), and the two partner lookups give \(j,i\), respectively. No other line contains either component. The right derivative on a first component has sign \((-1)^{\text{length of tail}}\), as checked in [Slots](TargetThinOrders/Slots.lean).

Take a list \(l\) of distinct remaining lines disjoint from \(q\). Its component length is even. Apply the peeling identity to \(i\) with \(j\) still in the centered tail. Its edge phase is \(-1\), and deletion of \(j\) leaves the whole tail of \(l\). In the second application, to \(j\), the partner \(i\) is absent from \(l\). Thus for any raw prefix \(P\) the fused reading with centered suffix \(i,j,P_l\) equals that with prefix \(P,i,j\) and centered suffix \(P_l\), **minus** that with prefix \(P\) and the same suffix. The sign is important. Iterating [complete_step](TargetThinOrders/Complete.lean) inserts the ordered product of the original factors \(e_q-1\), where \(e_q\) is the ordered raw pair.

Take the empty raw prefix and absolute values. The change of phase between the two centered conventions has modulus one. [one_line](TargetThinOrders/Identity.lean) restores the original vacuum and gives access to [the occupation expansion](../target_occupation_coefficients_20270101/README.md). Each summand is integrable, so the finite sum can be moved through the gauge integral. This yields the exact identity in the statement. A sublist of a roster without repetitions determines its indices. The [cardinality calculation](TargetThinOrders/Cardinality.lean) therefore has a binomial coefficient and no additional \(j!\). For \(j=0\) it counts the empty word once, and for excessive \(j\) the sum is empty.

For fixed \(j\), multiplying a slow bound through length \(2j\) by \((6N^4)^j\) preserves slowness. This proves the necessary direction of [centered_iff](TargetThinOrders/Criterion.lean). The sufficient direction takes the finite sum through \(\lfloor q/2\rfloor+1\) and the factor from Section 2. In particular, positivity was used **before** summing occupation weights. The proof needs no shape inequality for their gauge average.

## 4. The array and the order of limits

The [contact comparison](../target_thin_polynomials_20270102/TargetThinPolynomials/Contact.lean) supplies \(t_0,q\) from the fixed word and its frame. Now \(t\) denotes an integer projection radius. For each fixed \(t\ge t_0\), use [from_orders](TargetThinOrders/Forward.lean) at \(q+\mathrm{populationCap}(t,w)\). For clearance \(\delta>0\) and \(\theta<\mathrm{rate}\,\delta/(2p(m))\), [finite_compare](TargetThinOrders/Application.lean) bounds the absolute error by \(\exp(-\theta N)\) eventually in the cutoff. The onset may depend on the period, word, radius, clearance and exponent. Taking a positive allowed exponent gives convergence for that fixed radius. The original and projected boundedness and limit statements then follow in both directions on the original array. The same subsequence works for the prescribed limiting readings. There is no assertion for arbitrarily moving radii.

## 5. A strict distinction for abstract spectra

For \(n\ge1\) take the polynomials \(1\) and \(x^{2(n+1)}\), each normalized at \(x=1\). Mix them with probabilities \(w_n=(1+e^{n^2})^{-1}\) and \(1-w_n\). Division by the value at zero gives
\[
 R_n(x)=1+e^{n^2}x^{2(n+1)} .
\]
Every coefficient of fixed order is eventually the corresponding coefficient of \(1\). If \(1/s_n\) is slow for an eventually positive sequence, then eventually \(s_n\ge e^{-n/8}\). Hence \(R_n(s_n)\ge \exp(n^2-n(n+1)/4)>e^n\) for all large \(n\). This contradicts slowness. [Mixture](TargetThinOrders/Mixture.lean) proves the ratio and fixed-coefficient assertions, and [no_probe](TargetThinOrders/Separation.lean) proves the incompatibility for every such choice of \(s_n\). These are finite spectral polynomials. A realization by the prescribed Wilson ensemble would require a separate proof.
