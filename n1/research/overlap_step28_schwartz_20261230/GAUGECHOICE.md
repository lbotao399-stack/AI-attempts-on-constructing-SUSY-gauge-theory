# A gauge choice and a relative determinant bound

[Guide](README.md) · [Pressure application](FLATPRESSURE.md) · [Free inverse](FERMIGRID.md) · [Trace estimates](MASSLESSTRACE.md) · [Verification](VERIFY.md)

Let $U=\operatorname{fermionLinks}(W)$ on the coarse torus of volume
$V=N^4$. Use the fundamental chord $d(g)=\|g-1\|_{\rm op}$ and the
full fine Wilson action $S(W)$ of [the bulk estimate](BULK.md).
Wrapped links and arbitrary positions of the antiperiodic cuts are included.

## A periodic gauge estimate

Write $B(U)=\sum_{x,i}d(U_{xi})^2$. For any integer $1\le L\le N$
and any fine field, [`FlatGauge.control`](ChargeLimit/FlatGauge/Control.lean)
gives a site gauge transformation $g$ with

\[
 B(U^g)\le120 V/L+960 L^2 S(W).
\]

For a fixed direction $i$ put
$t_0(x)=1$, $t_{r+1}(x)=t_r(x-e_i)U_{x-e_i,i}$.
Let $A_j$ be the squared chord sum in direction $j$ and $P_{ij}$
the squared plaquette chord sum in plane $(i,j)$.
$P_{ij}$ is gauge invariant and [bounded by $8S$](ChargeLimit/FlatGauge/Plane.lean).
At depth $r+1$ the transformed transverse link equals the shifted
previous link times a [conjugated plaquette](ChargeLimit/FlatGauge/Trail.lean).
The inequality $(a+b)^2/(d+1)\le a^2/d+b^2$ for $d>0$ yields

\[
 \frac{A_j(U^{t_r})}{L+r}\le A_j(U)/L+rP_{ij}.
\]

Thus for $0\le r<L$ the cost is at most $2A_j+2L^2P_{ij}$.
Use $r=(x_i+z)\bmod L$ in representatives with one uniform
$z\in\mathbb Z/L$. At each $x$ the transverse link sees the
[uniform average of lengths](ChargeLimit/FlatGauge/Transverse.lean).
Axial links are one except at $r=L-1$ and $x_i=N-1$. Their
[average total cost](ChargeLimit/FlatGauge/Axial.lean) is at most
$4V/L+4V/N$ even when $L\nmid N$.

For previously treated directions with total cost $A$, some cut
leaves the enlarged set with cost at most $2A+8V/L+64L^2 S$.
Starting from the empty set gives the factor $1+2+4+8$.
The transformation is selected only in a pointwise bound between
gauge-invariant quantities. No measurable selection or change of
integration variables is required.

## Two linear estimates and a quadratic trace

Let $D$ be the field-dependent overlap, $D_*$ the free one,
$G=D_*^{-1}$, and $R=10^7\sqrt{B(U)}$. At every regular $U$,
[`FlatCost.physical`](ChargeLimit/FlatCost/Physical.lean) proves
for $E=D-D_*$

\[
 \|E\|_{\rm HS},\ \|EG\|_{\rm HS}\le1153R,\qquad
 |\operatorname{tr}(EXGY)|\le1153R^2\|X\|\|Y\|.
\]

Here $X,Y$ preserve each adjoint color and $X$ commutes with
$GG^\ast$. There is no upper cutoff on $R$.

* At a link $g$, the adjoint difference has norm at most $2d(g)$.
  Its [diagonal entries](ChargeLimit/FlatCost/Color.lean) are quadratic
  by orthogonality of the real columns.
  The [shifted sparse matrices](ChargeLimit/FlatCost/Sparse.lean)
  combine these estimates with the Green function row bound $24$.
  The [spin calculation](ChargeLimit/FlatCost/Hopping.lean) keeps both
  seam signs.
* For operators $A,B$ with $B$ free, a [cost](ChargeLimit/FlatCost/Cost.lean)
  $a$ bounds both norms. The three estimates on $A-B$ have $1153$
  replaced by $a-\max(\|A\|,\|B\|)$. To multiply by a second pair
  $(C,D')$ use $A(C-D')+(A-B)D'$ for both Hilbert–Schmidt estimates.
  For the trace expand the left $A$ further into $B+(A-B)$.
  The term with two differences is a [Hilbert–Schmidt pairing](ChargeLimit/FlatCost/Trace.lean).
  This gives a [submultiplicative cost](ChargeLimit/FlatCost/Algebra.lean)
  at any $R$. For the Hermitian Wilson matrix the physical spectral
  band makes the inverse-square-root series
  [summable with rate $2047/2048$](ChargeLimit/FlatCost/Sign.lean).
  This controls the entire series in the actual overlap.

## The logarithmic cost of small masses

Put $A=D_m$, $A_*=D_{*,m}$ and $F=AA_*^{-1}=1+H$.
The [massive contraction and inverse bounds](ChargeLimit/FlatDet/Massive.lean)
give $\|A\|,\|A_*\|\le1$ and $\|mA^{-1}\|,\|mA_*^{-1}\|\le1$
for $m>0$. On the whole closed mass interval $A_*$ is invertible.
The [exact factorization](ChargeLimit/FlatDet/Ratio.lean)
$H=EG(1-mA_*^{-1})$ ends in a [color-preserving factor](ChargeLimit/FlatDet/Factor.lean)
of norm at most two. Thus both $|\operatorname{tr}H|$ and
$\|H\|_{\rm HS}^2$ are at most $10^{21}B(U)$.

The upper estimate on $|\det F|$ is the exponential of
$\operatorname{Re}\operatorname{tr}H+\|H\|_{\rm HS}^2/2$ and includes
zeros. For $m>0$ the [singular values](ChargeLimit/FlatDet/Spectrum.lean)
$s_j$ of $F$ satisfy $s_j\ge m$ by $\|mF^{-1}\|\le1$.
In an orthonormal eigenbasis of $F^\ast F$, Cauchy–Schwarz gives
$\operatorname{Re}\operatorname{tr}F\le\sum_j s_j$. Hence

\[
 \sum_j(s_j-1)\ge\operatorname{Re}\operatorname{tr}H,\qquad
 \sum_j(s_j-1)^2\le\|H\|_{\rm HS}^2 .
\]

For $s\ge m$, $\log s\ge s-1-(2+4|\log m|)(s-1)^2$ by
[splitting at $1/2$](ChargeLimit/FlatDet/Log.lean).
Summing yields the [reverse price](ChargeLimit/FlatDet/Estimate.lean).
The Pfaffian ratio squared equals $|\det F|$.
Apply the gauge selection and
[exact gauge invariance](ChargeLimit/FlatDet/Vacuum.lean).
[`FlatDet.above` and `below`](ChargeLimit/FlatDet/Pointwise.lean)
give the inequalities used in [the integrated theorem](FLATPRESSURE.md).
