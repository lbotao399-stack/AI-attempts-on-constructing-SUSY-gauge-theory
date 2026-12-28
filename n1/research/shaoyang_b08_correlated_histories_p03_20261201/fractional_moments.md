# Structural fractional moments: what survives before the physical tail

Human operator: Guo Shaoyang. Author: ChatGPT, GPT-6 Astra Pro,
/root/structural_inverse. Bounded companion to the two-history product-pole theorem.
It uses another actual all-link source, not an auxiliary matrix model.

Input: n1/research/stage45_wilson_local_sublevel_20261128/local_pfaffian_sublevels.md
at e071c72aa4c73ff5faa50a160e38365ca1f70cc9, also present at PR245
6e08bd5efbb9995ed377675402aa3961b269e509.
Git blob: ade4470c7158f9ecf343bf57322264ce9a486b93.

## 1. A full-field inverse moment with an explicit shrinking exponent

Keep all definitions p,W,Z,Zabs,c,K and \(C_N=(Z_{\rm abs}/(Zc))^2\)
from the physical two-history note. Let \(r=4N^4\) be the number of
positive oriented links. Set

\[
F_p=\|p\|_\infty>0,\qquad F_K=\|K\|_\infty,\qquad
a=1+\frac1{4r}=1+\frac1{16N^4},\quad
s=\min\{1,(12r\beta)^{-1/2}\}.
\]

The cited original conditional sublevel theorem, applied to the *full*
r-link slice with \(W=|p|\) and \(f=p\), gives

\[
\mu_{\rm abs}(|p|\le\epsilon F_p)
 \le \min\{1,C\epsilon^a\},\qquad C=A_r s^{-7r}.
\tag{F1}
\]

Here \(A_r=rC_1/c_r\), \(C_1=256\),
\(C_0=5(2\pi)^4\), \(c_H=8/(3\pi^3)\), and

\[
c_r=\frac{c_H^r}
 {2e[C_0(\pi/2)^4]^r(2r C_1)^{4r}}.
\]

The original proof retains the actual fundamental Wilson gauge
weight, including the two lifts of each adjoint rotation. No
physical signed probability is introduced. The source theorem
admits every real mass; Z>0 and c>0 supply the normalizations on
the #223 window.

For \(0<q<a\), layer-cake integration with
\(X=F_p/|p|\) and split \(t=C^{1/a}\) yields

\[
\mathbb E_{\rm abs}(F_p/|p|)^q
 \le\frac{a}{a-q}C^{q/a}.
\tag{F2}
\]

Indeed, \(q\int_0^{C^{1/a}}t^{q-1}dt+
qC\int_{C^{1/a}}^\infty t^{q-1-a}dt
=C^{q/a}(1+q/(a-q))\).
The literal constant C above exceeds one. If a different valid
sublevel constant is used, it can be replaced by \(\max(1,C)\).

Two *independent* full histories and \(|K|\le F_K\) give the actual
fractional-moment estimate

\[
\boxed{
\mathbb E_{\rm abs}^{\otimes2}|X_d|^q
\le
 \left(\frac{C_NF_K}{F_p^2}\right)^q
 \left(\frac{a}{a-q}\right)^2C^{2q/a},
 \qquad 0<q<1+\frac1{16N^4}.}
\tag{F3}
\]

This includes a nonempty q>1 range at every finite N. For instance,
at \(q_N=1+1/(32N^4)\),
\(a/(a-q_N)=32N^4+2\). Neither this result nor its source has a
uniform-in-N q>1 range. The estimates do not supply a small value
of \(C_NF_K/F_p^2\), and their explicit dimension costs do not
provide the -5/2 N log N retained-determinant margin. They are
consistent with the actual q>=2 divergence at the regular crossings.

## 2. A dimension-independent conditional range, with its missing scale

The same source's one-link, actual-staple-width theorem gives
a stronger exponent when the denominator is normalized by its
*conditional* scale. Fix one original link e and its full exterior h.
For the original staple \(b_e(h)\), put
\(s_e=(1+\beta|b_e(h)|)^{-1/2}\), and let
\(F_e(p;h)\) be the supremum of \(|p|\) on the source's radius-s_e
cap about the staple maximizer. On every nonzero slice,

\[
\mu_{\rm abs}(|p|\le\epsilon F_e(p;h)\mid h)
 \le\min(1,A\epsilon^{5/4}),
\]

where A is the maximum of one and the absolute constant from that source. Consequently,

\[
\mathbb E_{\rm abs}
  [(F_e(p;h)/|p|)^q\mid h]
\le\frac{5/4}{5/4-q}A^{4q/5},
\qquad 0<q<5/4.
\tag{F4}
\]

The range is independent of N, beta and m at the stated conditional
normalization. For two independent copies, condition on both
exteriors h,h'. Write \(F_K(h,h')\) for the supremum of the *complete*
K over the two remaining links. Then

\[
\mathbb E[|X_d|^q\mid h,h']
\le
\left[
 \frac{C_N F_K(h,h')}
      {F_e(p;h)F_e(p;h')}
\right]^q
\left(\frac{5/4}{5/4-q}\right)^2 A^{8q/5}.
\tag{F5}
\]

To integrate (F5) one must bound the actual exterior expectation
of the displayed ratio. The one-link theorem proves no such
bound. Dropping these two exterior-dependent denominator scales
would erase exactly the missing inverse conditioning estimate.
In particular, (F4) is not a uniform physical Ward-determinant
margin and cannot turn a shared-exterior covariance into a small
number by itself.

The all-link route F3 avoids this unknown exterior moment at the
cost of a moment range shrinking to one. The one-link route F5
keeps the better range but exposes the genuine exterior scale.
Both statements preserve all original fields, all source terms,
the two independent histories and the common mass and coupling.
