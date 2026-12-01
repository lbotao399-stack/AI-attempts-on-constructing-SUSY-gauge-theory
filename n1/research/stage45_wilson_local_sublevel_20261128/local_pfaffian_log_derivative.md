# Sharp fractional moments for a single-link Pfaffian derivative

Use the original compact adjoint Wilson–Majorana regulator with
periodic gauge links and antiperiodic spin time. Let \(p(U)\)
be its original oriented Pfaffian, and normalize the absolute
sea by \(d\nu_{\rm abs}=Z_{\rm abs}^{-1}|p|e^{-\beta S_W}dU\).
Fix one elementary link \(e\) and a unit Lie direction \(n\).
For the actual left derivative \(X^n_e\), at every \(1\le q<2\)
one has the volume-uniform estimate
\[
  \mathbb E_{\rm abs}
    \left[\left|\frac{X_e^n p}{p}\right|^q
                   \,\middle|\, U_{\ne e}\right]
       \le C_q(1+\beta |b_e|)^{q/2}.                       \tag{1}
\]
Here \(b_e\) is the actual fundamental quaternion staple
and the conditional assertion is on slices of nonzero
normalization. Constants are independent of bare mass
and the other links. At \(p=0\) the ratio is interpreted
only under the weighted measure. It is the exact complete
first derivative of the original Pfaffian, including
all its spin and color coefficients.

For each fixed exterior, disintegrate the remaining
one-link Haar measure into circles of the left
one-parameter subgroup of \(n\). On a circle use the
fundamental quaternion angle \(\theta\) of period
\(2\pi\), so its physical Lie derivative is a fixed
multiple of \(\partial_\theta\).
The exact Wilson conditional gauge density becomes
\(e^{T\cos(\theta-\theta_0)}\), up to a constant,
where \(0\le T\le\beta |b_e|\) in the chosen Wilson
price normalization. The original Pfaffian is a
trigonometric polynomial of bounded degree \(d\)
on each such circle. In fact the [full link-degree
lemma](local_pfaffian_sublevels.md) gives adjoint
degree at most two. An adjoint rotation along a
fundamental circle contains only \(e^{\pm 2i\theta}\)
and constants, so \(d\le4\).
A circle on which this polynomial is identically
zero contributes zero to the conditioning numerator
and denominator.

The proof reduces (1) to the following uniform
circle inequality for nonzero Laurent polynomials:
\[
 \int |p'|^q |p|^{1-q} e^{T\cos\theta}\,d\theta
   \le C_{d,q}(1+T)^{q/2}
         \int |p| e^{T\cos\theta}\,d\theta .                \tag{2}
\]
A shift of the circle angle handles \(\theta_0\).
We now prove (2), including arbitrary real or complex
root locations and arbitrary multiplicities.

Multiply \(p(\theta)\) by \(e^{id\theta}\) and factor the
resulting ordinary polynomial as
\(A\prod_{j=1}^k(e^{i\theta}-z_j)\), \(k\le2d\).
The logarithmic derivative off its zeros satisfies
\[
       |p'/p|\le d+\sum_j |e^{i\theta}-z_j|^{-1}.
\]
It suffices to bound each root term individually.
Put \(w=\sqrt{1+T}\), \(x=w\theta\),
\(D_j=w|1-z_j|\) and
\(\rho_j(x)=w|e^{ix/w}-z_j|\).
In particular \(\rho_j(x)\le D_j+|x|\).
Let \(G_T(x)=e^{-T(1-\cos(x/w))}\) on \(|x|\le\pi w\).
It is uniformly bounded below on \(|x|\le1\) and
bounded above by \(Ce^{-c x^2}\) everywhere. The upper
bound follows from \(T/(1+T)\ge1/2\) for \(T\ge1\).
For \(T\le1\) the interval has uniformly bounded
length.

In the denominator,
\[
 \int G_T(x)\prod_i\rho_i(x)\,dx\ge c_d\prod_i(1+D_i).
                                                               \tag{3}
\]
Indeed \(D_i\ge3\) gives \(\rho_i\ge D_i-1\) on \([-1,1]\).
For each other root remove the set where
\(\rho_i<\eta_d\) from that interval. The unit-circle
chord of two points in \([-1,1]\) is at least
\(c|x-y|/w\), so each removed set has diameter at
most \(C\eta_d\). Choose fixed small \(\eta_d\) so
the complement of all such sets still has measure
at least one. Every \(\rho_i\) is bounded below there
by a fixed multiple of \(1+D_i\). This proves (3).

For the numerator at root \(j\), the factors with
\(i\ne j\) are bounded above by
\(\prod_{i\ne j}(1+D_i)(1+|x|)^k\).
The remaining factor has exponent \(1-q\). For
all \(D_j\), the integral of
\(e^{-c x^2/2}\rho_j(x)^{1-q}\) is bounded uniformly
in \(w,z_j\). If \(|z_j|<1/2\) this follows from
\(\rho_j\ge w/2\). Otherwise the exact chord identity
\[
 |e^{i\theta}-z_j|^2=(1-|z_j|)^2
       +2|z_j|\{1-\cos(\theta-\arg z_j)\}
\]
bounds \(\rho_j\) below by a fixed multiple of
the distance from \(x\) to the real set
\(w\arg z_j+2\pi w\mathbb Z\).
On the integration interval the relevant nearest
points have fixed finite multiplicity, and the
negative power is locally integrable for \(q<2\).
Away from these points its bound is uniform.
For \(D_j\ge4\), use the stronger pointwise
\(\rho_j\ge D_j/2\) on \(|x|\le D_j/2\).
Outside this region the Gaussian bound has an
extra \(e^{-c'D_j^2}\), which pays the same factor
\((1+D_j)^{1-q}\).
Thus
\[
  \int G_T(x)\rho_j(x)^{1-q}\prod_{i\ne j}\rho_i(x)\,dx
   \le C_{d,q}(1+D_j)^{1-q}\prod_{i\ne j}(1+D_i).            \tag{4}
\]
Keeping the powers of \(w\) in the rescaling,
(4) divided by (3) gives at most \(C_{d,q}w^q\)
for the original circle integral of the root factor.
This proves (2). Disintegrating the exact link
conditional and then integrating the remaining
links proves (1).

A complete gauge-force term formed with
\(\beta^{-1}X_e^n p/p\) therefore has
\(L^q(\nu_{\rm abs})\) norm at most \(C_q\beta^{-1/2}\)
for \(\beta\ge1\), since the original staple has
bounded size. This controls the complete
gauge-link logarithmic derivative rather than
an individual propagator entry. At a simple
Pfaffian zero with \(X_e^n p\ne0\), the local
\(q=2\) integral diverges logarithmically, so the
endpoint cannot be included in this bound.
The estimate is for the original absolute sea.
The physical signed normalization and the
separated source overlaps require their own estimates.
