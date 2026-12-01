# Undamped electric quadratic forms for physical modular-filtered source transport

Use the original positive gauge-projected Wilson–Majorana transfer \(T\)
at the near-pole mass, in the native electric frame, with AP period \(N\)
and true signed normalization \(Z=\operatorname{Tr}(T^N)>0\).
The physical Casimir \(X=C_e/\beta\) is taken in this same frame.
Use the support of \(T\) in its spectral calculus. One may assume
injectivity on the physical space when \(T=K^{1/2}AK^{1/2}\) with
positive injective \(K,A\) and a reducing physical projection.

Take a bounded actual gauge-preserving mark \(M\), for example a
fixed smooth-clipped local magnetic–Majorana insertion; retain any
bounded representation cutoff imposed on an electric-generator mark.
Put \(H=-N\log(T/\|T\|)\). For \(f\in C_c^\infty(\mathbb R)\) define
\[
 M_f=f(\operatorname{ad}_H)M
     =\int_{\mathbb R}\widehat f(t)e^{itH}M e^{-itH}\,dt ,
 \qquad f(x)=\int_{\mathbb R}\widehat f(t)e^{itx}\,dt .
\]
The integral is valid weakly and every operator is physical. This
filters energy *differences*, not either individual energy. A fixed
Gaussian \(f(x)=e^{-x^2/R^2}\) is also allowed. The filtering modifies
the mark, not physical heat lengths; it need not preserve local
Euclidean support. Choose \(f\) real even if preserving self-adjointness.

Let \(a,b\ge0\), \(2a+b=N\). A positive reflected root state is
\(S_f=B_fB_f^\dagger\), \(B_f=T^a M_fT^{b/2}\). On the finite
spectral core the matrix entries prove the bounded product identity
\[
 B_f=T^{N/2}\big(e^{(b/2N)(\cdot)}f\big)(\operatorname{ad}_H)M .
\]
The Fourier norm gives a uniformly bounded right factor at every
thermal separation, with
\(C_f=\sup_{|u|\le1/2}\|\widehat{e^{u(\cdot)}f}\|_1<\infty\).
The product identity extends by boundedness; no inverse of \(T\)
is applied to an arbitrary source vector. Thus
\[
 0\preceq S_f\preceq C_f^2\|M\|^2 T^N .
\]
It also holds at \(a=0\). This is a comparison on the original physical
space, not a spectral-radius comparison between open and Gauss cuts.

For a fixed finite reflected half word with several bounded filtered
marks, let
\(B=T^{a_0}M_{1,f_1}T^{a_1}\cdots M_{r,f_r}T^{a_r}\)
with \(\sum_{i=0}^r a_i=N/2\) and each \(a_i\ge0\). Move heat only
across the explicit filtered factors, on the finite spectral core:
\[
 B=T^{N/2}\prod_{i=1}^r
    \big(e^{(s_i/N)(\cdot)}f_i\big)(\operatorname{ad}_H)M_i,
 \qquad s_i=\sum_{j=i}^r a_j .
\]
Each conjugated factor is bounded because \(s_i\le N/2\). Strong
spectral truncations establish the identity without changing the order
of the factors. The same domination follows with constant
\(\prod_i C_{f_i}^2\|M_i\|^2\); all heat lengths are the original ones.

For \(P_R=1_{\{X>R\}}\), positivity and bounded monotone tests give
\[
 \frac{\operatorname{Tr}(XP_R S_f)}{Z}
 \le C_f^2\|M\|^2\frac{\operatorname{Tr}(XP_R T^N)}{Z}.
\]
The original #53 true electric first-moment uniform integrability
at vanishing real mass therefore propagates into this reflected
bounded filtered source state. No commutation between the electric
Casimir and the transfer is assumed. Finitely many different electric
links use the sum of their dominated first moments. Mixed reflected
marks with common \(a,b\) follow by Hilbert–Schmidt Cauchy–Schwarz,
using the positive absolute form of the insertion and allowing
different bounded operators and fixed profiles.

In this restricted positive reflected channel one can remove electric
damping after propagation for an ordered quadratic root factor and
the actual scalar \(q\) contact of the joined kinetic read.
The physical joined symbol satisfies
\(\left|\beta R_\ell(\beta)\right|\le C(1+X)\); ordered generators
\(j_a j_b\) on one link are bounded per spin by \(X\). Distinct links
use \(X+X'\). Fixed joint representation truncation reduces damping
removal to uniform convergence of the relative electric factors
on compact labels in the iterated cutoff/weak-damping limit (on a
compact scaled label, use the Bessel Gaussian asymptotic).
The tail bound disposes of the complement. This retains the
electric insertion's unweighted angular and contact pieces at the
original \(Z\); derivatives on other sources and full overlapping Ward
words are not identified with this reflected channel. Division by
the true filtered source norm still needs an independent lower bound,
or a uniform bound on \(C_f^2\|M\|^2/(\operatorname{Tr}S_f/Z)\).

## Missing estimate for removing the modular filter

This comparison removes the electric **root insertion** damping,
not the modular filter nor any pre-existing external source clipping.
The Fourier constant generally grows with physical energy bandwidth.
An unweighted heat-tail estimate does not justify removing the
filter in an unbounded quadratic insertion: the high-gap vectors
can carry an order-one Casimir-weighted square norm while their
ordinary norm tends to zero. Spectral truncations on individual link
representations also have cutoff-dependent operator norms before
modular filtering. A sufficient additional input for the original mark
is that its high-physical-gap part tends to zero in the joint
\(X^{1/2}\)-weighted Hilbert–Schmidt norm at the same reflected root
and original \(Z\). No Ward slope or score claim.
