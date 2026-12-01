# Sharp temporal range cost for a positive Wilson lift

Let \(m=-a\) in the negative cap, with \(N\sqrt a\) sufficiently
large; use the original AP temporal shift. Suppose a positive
semidefinite update \(L\), with \(\|L\|\le C_0 a\), is block
diagonal over original time slabs of length at most \(b\),
and makes the original Wilson real part nonnegative on every
field. Then
\[
 \operatorname{rank}L\ge c_{C_0}N^4
          \max(a^2,a^{3/2}/b).
\]
It suffices to test the flat field. On the lowest AP temporal
plane wave with momentum \(\pi/N\), combined with the spatial
spin-color projection \(P_S\) of \(W_{\rm sp}\le a/4\), the
full free Wilson real part is at most \(-a/2\). Let \(P_1\)
be the product projection. It has rank \(\dim P_S\ge
cN^3 a^{3/2}\) by counting spatial lattice momenta. Each
slab compression \(\chi_I P_1\chi_I\) has norm \(|I|/N\).
Positivity forces
\[
 \tfrac a2\dim P_S\le \operatorname{Tr}P_1L
 \le (b/N)C_0a\operatorname{rank}L .
\]
Independently the full AP flat four-dimensional low space
\(W_{\rm sp}+W_{\rm time}\le a/2\) has dimension at least
\(cN^4a^2\), and its compression of \(L\) is positive definite.
That proves the other lower bound without a slab assumption.

There is a matching pointwise algebraic upper bound. Use
balanced slabs with lengths between constants times \(b\)
and discard the positive inter-slab Wilson kinetic bonds,
including the AP seam if it lies on a slab boundary. The
result \(W_{\rm slab}\) is the sum of covariant periodic
spatial and Neumann temporal block kinetic forms. Inside
a slab the scalar comparison heat trace in the temporal
coordinate obeys \(C(1+|I|\sqrt a)\) at heat time \(1/(2a)\)
by \(1-\cos(\pi j/|I|)\ge2j^2/|I|^2\). The spatial trace
factor is \(C(1+N^3a^{3/2})\). Magnetic closed walks are
bounded in absolute trace by the scalar walks, also with
boundary holding weights. Consequently
\[
 P=\mathbf1_{[0,2a)}(W_{\rm slab}),\quad L=2aP,\qquad
 \operatorname{rank}P\le C(1+N^3a^{3/2})(N/b+N\sqrt a).
\]
The projector is real, gauge covariant and spin scalar.
Since the true \(W\) dominates \(W_{\rm slab}\), the lifted
real part has gap \(a\). The usual fast/slow Schur and scalar
shift on \(P\) give the pointwise oriented Pfaffian and finite
source comass majorization. This does not require the true
time bonds to disappear from the actual Schur or physical sources.

Thus a genuine \(N^4a^2\) rank needs temporal range at least
of order \(a^{-1/2}\) when the update norm is \(O(a)\).
A single-slice modification cannot inherit the four-dimensional
rank and retain the existing same-slice positive cone comparison.
For growing slabs, that comparison has not been proved:
the new quadratic block crosses original time slices.
This statement does not exclude a blocked positive construction.
For example, adding even reweighting factors supported within
each slab can preserve the reflection form at a chosen slab
interface by splitting the two reflected halves; that observation
does not give the required relative bound on the blocked transfer
or the actual signed denominator.
