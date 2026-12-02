# One-link conditional means for the complete fixed-negative Ward rows

This is an exact variance reduction on the positive regular reference
of [the joint Ward certificate](JOINT_SIGNED_WARD_RATIO_CERTIFICATE.md),
not a native endpoint evaluation or a claim of an independent global
sampler. Keep the original negative fixed-\(d_0\) regime and both
complete independently integrated histories.

Freeze every link except a chosen fundamental quaternion \(q\in S^3\).
The Wilson action contributes \(e^{w\cdot q}\), with its actual staple
\(w\). The full undivided Ward row vector \(r(q)\) is polynomial in
the entries of \(q\) of bounded degree independent of the volume:
the adjoint link is quadratic, its two-endpoint change has bounded
rank, and clover leaves have bounded fundamental degree. The exact
bordered Pfaffian expansion supplies all original source contacts
and never divides by the physical Pfaffian. Finite sums over
spatial sites or time clocks do not raise the degree of each term.
Thus the actual conditional vector replacing \(r/|p_*|\) is
\[
 \frac{\int_{S^3}r(q)e^{w\cdot q}\,dq}
      {\int_{S^3}|p_*(q)|e^{w\cdot q}\,dq}.
\]
The numerator is the constant-coefficient differential operator
\(r(\partial_w)\) acting on \(2I_1(|w|)/|w|\), with its analytic value
at \(w=0\). Equivalently use the entire positive weight series plus
the exact sphere monomial moments on each row coefficient.

The reference \(p_*\) is everywhere nonzero at the fixed-\(d_0\)
regularization. One link changes the regular skew matrix and its
local mask by a bounded-rank derivative of bounded norm.
Consequently the variation of \(\log|p_*|\) along a unit link path
has absolute value bounded by \(C_{d_0}\) from its gapped inverse.
An anchor evaluation on this link gives a volume-independent
multiplicative bound on that factor relative to the anchor.
A certified three-dimensional quadrature can enclose the
positive denominator using its Lipschitz ratio bound and the known
staple weight. A pure staple proposal with that same anchor
ratio also gives an exact conditional rejection sampler with
a fixed-\(d_0\) acceptance envelope; it does not yield exact
independent draws of the full reference by itself.

Take the conditional expectation of the original complete row
vector separately on each independent history. Its covariance
is reduced in positive order by the mean conditional covariance.
Hence both the linear and degenerate quadratic covariance terms
in the order-two joint Ward U-statistic decrease in positive
order in every scalar contrast, even an indefinite wedge:
the latter term contracts \(\Sigma\otimes\Sigma\), and
\(0\preceq\Sigma'\preceq\Sigma\) implies
\(\Sigma'\otimes\Sigma'\preceq\Sigma\otimes\Sigma\).
The same argument permits zero-mean Haar controls from divergence
of a local vector field against the reference weight, if the
control variance is finite and the regression fit is fixed or
uses a separate pilot. No measured variance reduction,
actual signed clock values, determinant margin, or score is
claimed.


If the link to integrate out is chosen uniformly and independently
for each complete history, the gain is strict in every nonconstant
row direction. Indeed its variance loss is the average of
\(\mathbb E\operatorname{Var}(r/|p_*|\mid U_{\ne e})\)
over all links. If a linear combination has zero loss, it is
measurable outside each separate link. The reference has a strictly
positive density relative to product Haar, so these measurability
statements hold for product Haar as well. Coordinate Haar projections
commute, and their product projects to constants. Thus zero loss
holds exactly in the kernel of the original row covariance.
After restricting to its range, the regression factor is a strict
positive-order contraction and its tensor product strictly reduces
every nonzero degenerate variance contribution. This proves strictness
for a signed U-statistic contrast whenever its original variance is
nonzero, without claiming an effective uniform contraction factor.


### Fixed-size anchor update for the conditional weight

If \(S_e\) is the common fixed set of rows and columns changed by
the link, including every dependent regular mask site, use one
anchor matrix \(A_0=A_*(q_0)\). Then
\[
 \frac{|p_*(q)|}{|p_*(q_0)|}=
 \left|\det\!\left(I+(A_0^{-1})_{S_e,S_e}
                    (A_*(q)-A_0)_{S_e,S_e}\right)\right|^{1/2}.
\]
This is the ordinary finite-rank determinant lemma for the invertible
regular anchor, not a physical Pfaffian division. After obtaining the
one global inverse block, all regular-weight evaluations are fixed-size.
The native numerator polynomial can likewise be reconstructed by a
fixed unisolvent interpolation in sphere harmonics of degree at most
the linkwise degree, using **undivided** bordered Pfaffian evaluations
even at physical zeros. Cells of maximum geodesic diameter \(h\)
enclose the denominator by relative factors
\(\exp[\pm(\lVert w\rVert+C_{d_0})h]\) times its anchor-rule integral
with exact Haar cell masses; the mesh accuracy does not depend
directly on volume. Any implementation must propagate quadrature
error into the final signed enclosure. A finite set of exact conditional
updates still does not constitute independent whole-volume sampling.
