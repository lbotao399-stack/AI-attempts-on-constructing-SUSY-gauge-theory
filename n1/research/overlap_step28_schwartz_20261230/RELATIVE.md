# A complex Wilson neighborhood with uniform control of the relative determinant

[Trace estimates](MASSLESSTRACE.md) · [Physical positivity](MASSPOSITIVE.md) · [Growing periods](GROWING.md) · [Verification](VERIFY.md)

Fix a cut. Put $H_0$ equal to the Hermitian Wilson operator of the
trivial field, $D_0$ equal to its overlap, and $G=D_0^{-1}$.
Consider an arbitrary complex square matrix $H$ on the same component
space. [`Relative.Bound cut E a`](ChargeLimit/RelativeBound.lean)
for $E=H-H_0$ asks that

$$
  \|E\|_2,\ \|EG\|_2\le a,\qquad
  |\mathrm{Tr}(E X G Y)|\le a\|X\|\|Y\|
$$

for every color-preserving $X,Y$ with $[X,GG^\ast]=0$.
Here the subscript 2 means Hilbert–Schmidt. The [row and color
tests](MASSLESSTRACE.md) suffice for these conditions.

## Transfer through the sign series

Let $S(H)=I-H^2/256$ and use the article's binomial continuation
$D(H)=(1+\gamma_5(H/16)\sum_{k\ge0}c_k S(H)^k)/2$.
For a regular physical field this is exactly `Paper.overlap` by
the functional calculus identity. For a complex perturbation the
same convergent series defines the continuation.

* For $a\le1/1024$, [`linear`](ChargeLimit/RelativeOverlap.lean)
  gives the three bounds again for $D(H)-D_0$ with constant
  $558080\,a$.
* For $a\le1/1116160$, put $M=(D(H)-D_0)G$. Then $\|M\|_2\le1/2$
  and $|\mathrm{Tr}\,M|\le1/2$. The [relative
  determinant](ChargeLimit/RelativeRatio.lean)
  $F(H)=\det(I+M)=\det D(H)/\det D_0$ is nonzero with
  $|F(H)|\le e$. It is [complex differentiable](ChargeLimit/RelativeAnalytic.lean)
  at every such point.
* On regular real fields [`relative_pf` and
  `positive`](ChargeLimit/RelativeGluino.lean) identify $F$ with
  the square of the normalized massless Pfaffian and prove strict
  positivity of the original oriented Pfaffian. The sign uses
  `Paper.gluino_nonneg` as well as nonvanishing.

## Why the bound is independent of the period

For $0\le r\le1$, [`Cost cut r A B t`](ChargeLimit/RelativeCost.lean)
requires a color-preserving baseline $B$ commuting with $GG^\ast$,
$\|B\|\le t$, and the three perturbation bounds for $A-B$ with
constant $r(t-\|B\|)$. Costs add and multiply. In the product,
the two linear terms use the free insertions and the quadratic
term uses the [double insertion](ChargeLimit/RelativeProduct.lean).
The factor $r^2$ is at most $r$. The conditions are
[closed](ChargeLimit/RelativeClosed.lean), so simultaneous
convergence of the two operator series and a scalar cost majorant
suffices for [summation](ChargeLimit/RelativeSum.lean).

Take $r=1024a$. The free slack has norm at most $511/512$, and
[`contract`](ChargeLimit/RelativeSlack.lean) bounds the cost of the
two slacks by $1023/1024$. Since $|c_k|\le1$, the series costs at
most 1024. The [sign](ChargeLimit/RelativeBinomial.lean) then costs
at most 1088, and the overlap at most 545. Finally,
[the determinant inequality](ChargeLimit/RelativeExponential.lean)
uses the exact cancellation

$$
 \|I+M\|_2^2-\dim=2\Re\mathrm{Tr}\,M+\|M\|_2^2 .
$$

This is a bound on a ratio. The absolute free Pfaffian can itself
be exponentially small in the volume.
