# Independent AI review of the positive-cut Gaussian moment theorem

**24 November 2026. Reviewer: GPT-6 Astra Pro, compact-complement agent.
Human operator: Li Botao. This is an independent AI scope and proof
review, not external human refereeing or formal verification.**

Reviewed source:
[positive_cut_gaussian_stability.md](../curved/positive_cut_gaussian_stability.md),
authored by the coordinating agent.

## Accepted statement

For complete positive matrices satisfying
\[
 H-\sum_iV_i\ge c\mathbf1,\qquad H\le M\mathbf1,\qquad V_i\ge0,
\]
with the \(V_i\) supported on disjoint full coordinate blocks, the
source proves the uniform positive-quadratic moment estimate for every
Gaussian forest interpolation of \(H^{-1}\). The determinant cost
depends on the rank of the removed positive forms, not on the exterior
volume. It also proves an all-order Gaussian smoothing bound without
differentiating a hard cutoff. I accept these statements on their
displayed hypotheses.

## Matrix and normalization checks

Conjugation by \(H^{-1/2}\) gives
\[
 H^{-1/2}VH^{-1/2}\le1-cH^{-1}\le(1-c/M)\mathbf1.
\]
The equality of the nonzero spectra of the two positive products
transfers this to \(V^{1/2}H^{-1}V^{1/2}\).
The block Schur map defined by a positive semidefinite forest matrix
with unit diagonal is positive and preserves the identity. Since
\(V^{1/2}\) is block diagonal on exactly that partition, it commutes
with this map in the precise entrywise block sense used in the proof.
This verifies the forest-uniform bound. Arbitrarily overlapping
supports could not be treated as distinct blocks by this argument;
their complete overlap components must first be joined.

For the actual curved numbers,
\[
 \kappa=\frac{1/6816}{25}=\frac1{170400},\qquad
 p=\frac{340800}{340799},\qquad
 p(1-\kappa)=\frac{340798}{340799}.
\]
Thus the determinant margin is exactly \(1/340799\), and
\[
 \frac1p+\frac1{340800}=1.
\]
The complete positive Gaussian integral is
\[
 \det(1-pC_T^{1/2}VC_T^{1/2})^{-1/2}.
\]
All eigenvalues outside the rank of \(V\) are one and cancel. The
bound \(340799^{\operatorname{rank}V/2}\) is therefore justified
without a volume-dependent comparison of two entire determinants.
The tilted inverse covariance obeys the claimed positive lower
bound \(c/340799\).

There are 732 real gauge coordinates per coarse cell, so
\[
 \operatorname{rank}V\le732|J|,\qquad
 732/2=366,\qquad366\cdot81=29646 .
\]
The resulting collar cost in the source and the per-bad-cell cost in
the compact support summation have the correct factors.

## Smoothing and the coordinate-factorial information

The choice \(c_0=1/(2M)\) makes \(C-c_0\mathbf1\) positive and
\(c_0\|V_i\|\le1/2\). Gaussian convolution of the full insertion is
therefore well defined. Differentiating the Gaussian density gives
the exact Hermite formula even when the insertion contains its
original hard good/bad indicator.

For the canonical multi-index \(\nu\), Cauchy's formula on the
polytorus with \(r_j^2=\nu_j/(q+1)\) gives
\[
 \|H_\nu\|_{L^q}
 \le[e(q+1)]^{|\nu|/2}\sqrt{\nu!}.
\]
The intermediate inequality follows coordinate by coordinate from
\(\nu_j!\le\nu_j^{\nu_j}\). The source may then replace
\(\sqrt{\nu!}\) by \(\sqrt{|\nu|!}\), but the stronger first version
must be retained for the subsequent coordinate-level tree summation.
It allows the unordered child sum
\[
 \sum_\nu\frac{\sqrt{\nu!}}{\nu!}\prod_jt_j^{\nu_j}
   =\prod_j\sum_{n\ge0}\frac{t_j^n}{\sqrt{n!}},
\]
whereas replacing the factorial prematurely loses this product.

Under every forest interpolation, the independent convolution
variables on distinct blocks remain independent. After applying
Hölder to the entire product, their Hermite moments factor. The
insertion moment is exactly the positive-cut moment already proved.
There is therefore no need, for this estimate, to dominate all
interpolated Gaussian densities by a second product Gaussian and
charge a determinant cost to an extended source support.

The numerical smoothing coefficient is
\[
 \frac{e(q+1)}{c_0}
   =50e\cdot340801=17040050e .
\]
For a tree with \(n\) vertices the total derivative order is
\(2(n-1)\), giving the source's displayed \((17040050e)^{n-1}\).

## Scope preserved

The coefficient application needs individual scalar-coefficient
envelopes before their sum. A pointwise supremum of an already
summed polynomial is insufficient. This stronger interface is now
provided by the global Majorana atom construction and the exact
compact identity.

The reviewed theorem supplies moments and assigned derivatives for
specified disjoint support blocks. It does not itself prove the
full overlap/forest summation, complex coarse-background substitution,
or repeated interacting-step closure. The exact compact integral and
its physical scalar and source normalization must still accompany
that application. No milestone completion is inferred from this
review alone.
