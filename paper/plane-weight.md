# What remains after removing the bulk of the evolution scalar?

[Step 5](main.tex#L171) · [The two halves](reflection.md#the-positive-form) · [Finite evolution](fock.md#the-exact-finite-time-integral) · [Exact tests](check_plane_weight.py)

The physical measure in Step 5 has **no** extra gauge factor. Here
one can prove the reflected lower bound with a factor that depends
mainly on links near the two reflection planes. The last equation
gives the error that must still be controlled to remove it.

## Reflect each half into itself

Take the [two-link lattice](reflection.md#the-auxiliary-integral-on-the-articles-lattice)
with even matter period $N$. Keep the links on the two planes fixed.
Write $V,W$ for two positive halves. The glued field $(V,W)$ uses
the reflection of $V$ on the negative side and $W$ on the positive
side. Each plaquette belongs to a closed half, so both diagonal
gluings are allowed whenever $(V,W)$ has positive gauge weight.

For the Hermitian Wilson kernel $H_W$ and its positive spectral
projection $P$, write

$$
 T(V,W)=\operatorname{Tr}(H_WP)=\tfrac12\operatorname{Tr}|H_W|,
 \qquad
 \Delta T(V,W)=\tfrac12 T(V,V)+\tfrac12 T(W,W)-T(V,W).
$$

The first equality with the absolute value uses $\operatorname{Tr}H_W=0$.
These quantities are gauge invariant. On either diagonal extend the
gauge transformation of the retained half by reflection. Its values
agree on the planes. We claim

$$
 \boxed{0\le\Delta T(V,W)\le12N^3.}
$$

Use the [reflection proof](reflection.md#the-positive-form) at mass
one with empty insertions. Before integration, each channel string
gives a product of a half amplitude at $W$ and the conjugate at $V$.
With the constant plaquette weight one, the limit is the positive
semidefinite kernel

$$
 (V,W)\longmapsto
 \det(1+e^{2uH_W})^{1/2}=
 e^{uT(V,W)}
 \prod_{\substack{j\\\text{Wilson eigenpairs}}}
 (1+e^{-2u|h_j|}),
$$

by the [mass-one identity](auxiliary.md#every-coefficient-at-finite-time).
Here $h_j$ is the eigenvalue on pair $j$ and $u>0$ the evolution
time. The product lies between one and $2^{6N^4}$. Apply the
two-by-two determinant inequality, take logarithms, divide by $2u$
and send $u$ to infinity. This gives the lower bound.

For the upper bound delete both crossing blocks. The remaining
matrix is the average of $H_W$ and its conjugate by the sign of
the half. The trace norm $\operatorname{Tr}|\cdot|$ cannot increase.
On each plane there are $N^3$ crossing hops, each of rank six and
norm one, and their adjoints. Hence deletion changes $T$ by at
most $2\cdot2\cdot6N^3/2$. The deleted matrix is a direct sum.
Reflection changes the sign of each half kernel up to unitary
conjugacy, so its contribution cancels from $\Delta T$. This proves
the bound, including the case $N=2$ where the two hops join the
same rows.

The [mixed derivative for two adjacent layers](plane-deficit.md)
gives a matching lower bound in the power of $N$ on specific
backgrounds. This prevents a uniform comparison even if one
optimizes over all positive semidefinite scalar kernels.

## Keep only a strip

On the [support of the article](regulator.md) all three kernels
satisfy $(19/25)1\le H_W^2\le49\cdot1$. In each trace put
$K=1-H_W^2/49$, so $0\le K\le(1206/1225)1$. The scalar binomial
expansion gives

$$
 T=\frac72\operatorname{Tr}
 \left(1-\sum_{\substack{j\ge1\\\text{square-root series}}}
 \frac{\binom{2j}{j}}{4^j(2j-1)}K^j\right).
$$

The positive coefficients sum to one by taking the scalar argument
up to one. Stop after $j=L$ in the three terms of $\Delta T$ and
clip the difference to $[0,12N^3]$. Denote the result by $\Delta T_L$.
Every omitted trace has the same sign of error. The two diagonal
errors enter as an average. Thus

$$
 |\Delta T-\Delta T_L|
 \le42N^4(1206/1225)^{L+1}.
$$

Only links within $2L$ fine time steps of the planes enter
$\Delta T_L$. In fact $\operatorname{Tr}K^j$ counts closed walks
with at most $2j$ hops, including stationary terms. Walks confined
to one open half cancel by reflection, since the number of Wilson
factors is even. A remaining walk touches a plane and has at most
$4j$ fine edges. From any vertex take the shorter way along the
walk back to a plane.

Consequently, if $p>0$ and

$$
 L\ge\frac{1225}{19}\log(42uN^{4+p}),
$$

then $|u(\Delta T-\Delta T_L)|\le N^{-p}$. The two factors
$e^{-u\Delta T}$ and $e^{-u\Delta T_L}$ agree within a multiplicative
factor $e^{N^{-p}}$ even if both are very small.

## Divide by the vacuum with the same factor

Use the [smooth massless law](large-fields.md), with $0<g\le2^{-11}$,
the stated maximum and half-height conditions on the cutoff, and
$\beta=4/g^2$. Write $\langle\cdot\rangle$ for the **physical**
expectation. For a positive-half polynomial $F$ put
$O=F\,\Theta F$ in [decreasing time order](reflection.md#which-side-comes-first).
Let $M$ bound the operator norms of both exterior insertions
$A(F)$ and $A(\Theta F)$ uniformly in the links. One can sum the
absolute coefficient bounds, counting a factor two per raw gluino
and one per doubled letter. Use the same choice of field throughout.

Put $s=\min(g,1/u)$. Then

$$
 \boxed{
 \frac{\langle e^{-u\Delta T}O\rangle}
      {\langle e^{-u\Delta T}\rangle}
 \ \ge\
 -M^2\, 2^{1184N^4+17} e^{48N^4}s^{-144N^4-3}
 \sqrt{\exp(6N^4 e^{-4u\sqrt{19/25}})-1}.}
$$

To see this, multiply the half insertion at $W$ by $e^{-uT(W,W)/2}$.
The reflected insertion acquires $e^{-uT(V,V)/2}$. These are permitted
half coefficients. Apply the [positive form](reflection.md#the-positive-form)
at comparison mass zero. At each glued field the resulting integrand,
apart from the gauge weight, is

$$
 e^{-u\Delta T}
 \left\langle\Omega_+, A(O)
 e^{-uT(V,W)}\Gamma(e^{uH_W})\mathcal P(J_{\rm spin})\right\rangle .
$$

Replace the evolved vector including $e^{-uT(V,W)}$ by the occupied
unit vector. By [orthogonality of the pair excitations](fock.md#the-exact-finite-time-integral)
the error is at most $M^2$ times the square root in the box.
Here $e^{-u\Delta T}\le1$. The [ordered identity](fock.md#the-ordered-identity)
identifies the new integrand even at a zero of its local vacuum.
Hermitian symmetry follows by reflecting the field and interchanging
the two halves. Equivalently, take the pointwise occupied-state
limit after division by the real symmetric scalar $e^{uT(V,W)}$.
Normalize each plaquette weight by its maximum, so the integral of
the absolute error satisfies the same bound.

It remains to bound the vacuum in this normalization. Restrict to
the [tree gauge balls](large-fields.md#integrate-before-dividing) of
angular radius $s/8$. Every plaquette has distance at most $s/2$
from one. The normalized gauge factors are at least $1/4$, because
$s\le g$. Each of the three gluings has all its links in these
balls or equal to one. A two-link adjoint hop changes by at most
$4s/8$, and the eight spin coefficients have norm one. Thus

$$
 \|H_W-H_W(1)\|\le4s,\qquad
 |T-T(1)|\le\tfrac12(12N^4)4s,\qquad
 u\Delta T\le48N^4 .
$$

The [interpolation bound](large-fields.md#interpolation-to-real-link-variables)
uses only the radius of the balls. With $g$ replaced there by $s$,
the integral of the massless oriented vacuum over the balls is at
least $2^{-176N^4-17(48N^4+1)}s^{144N^4+3}$ before the plaquette
factors. Multiplication by $4^{-96N^4}e^{-48N^4}$ gives

$$
 \frac{Z_A}{W_\beta(1)^{96N^4}}\langle e^{-u\Delta T}\rangle
 \ge 2^{-1184N^4-17}s^{144N^4+3} e^{-48N^4}.
$$

This proves the boxed inequality. The small ball is only used in
the denominator. The positivity argument still integrates over all
allowed fields.

## Is positivity exact at finite time?

No. Fix any even $N\ge4$ and any finite $u>0$. Even with the
factor $e^{-u\Delta T}$, the **massless occupied-state** form has
a negative direction for all sufficiently large $\beta$. The
direction can depend on all three parameters.

First check the size of the factor on the [flat histories](reflection-test.md#which-pfaffian-enters).
In the two equal gluings the holonomy is trivial. In a mixed gluing
the two charged colors have phases $z,z^{-1}$ on the unit circle.
Keep the spatial momentum notation $d,s$ of that calculation.
In one color the time phases satisfy $t^N=-z$. The Wilson square
is $1+d^2+s-d(t+t^{-1})$ and the four spin slots give twice its
positive square root in $T$. Thus $K$ of the square-root series
has eigenvalue

$$
 \frac{48-d^2-s+d(t+t^{-1})}{49}.
$$

The Laurent coefficients of this expression are nonnegative
since $0<d\le6$ and $0<s\le3$. For $z=-1$ subtract the sum over
$t^N=-1$ from the sum over $t^N=1$. On $t^k$ the difference is
$2N$ for $k$ an odd multiple of $N$ and zero otherwise. Every
power contributes nonnegatively, and the first positive difference
is $4N(d/49)^N$ at power $N$. For any phase, powers below $N$
cancel. The free bound $H_W^2\ge1$ gives

$$
 0<\Delta T\big|_{z=-1}\le42N^4(48/49)^N .
$$

For the sign test use the [normalized holonomy function](reflection-modes.md)
of the Pfaffian, now multiplied by
$\exp(u[T(z)-T(1)])$. Here $T(z)$ includes all three colors.
The new factor is real and even in the angle. As in the
[two-ray proof](reflection-modes.md#two-rays-in-the-holonomy-plane),
the radicands are nonzero on the positive real ray. At the chosen
negative branch point $z_*$ each square root has a finite limit
along the continuation path, including those tending to zero.
The exponential therefore has a finite **nonzero** limit. It cannot
cancel the divergence of the Pfaffian. The same power-series
argument gives infinitely many negative Fourier coefficients.

In the [gap integration](reflection-test.md#why-only-a-center-sign-remains)
replace $p(U)$ by $p(U)e^{-u\Delta T}$. This function still lies in
$[0,1]$ on the support, is continuous there and is invariant under
the two independent slab gauge averages. The two center signs
disappear in every gluing. In the flat limit each diagonal has
trivial holonomy, because every transport is retraced in the
reflected copy. The mixed gluing retains $z$. Thus the new
Fourier test gives the same strict sign after localization to
gauge-invariant polynomials. The proof works also for the strip
factor when $L<N$, since then $\Delta T_L=0$ on the flat histories.
This is consistent with the small lower bound above. That bound
keeps the norm of the insertion and the coupling in the estimate.

## What would remove the extra weight?

For $u=N^5$ the right side tends to zero faster than any inverse
power of $N$ if $M$ and $1/g$ grow at most polynomially. Indeed
$e^x-1\le2x$ for $0\le x\le1$, so the logarithm of the absolute
bound is at most

$$
 -2N^5\sqrt{19/25} + (1184N^4+17)\log 2 +48N^4
 +(144N^4+3)\log(1/s)+\log(\sqrt{12}N^2 M^2)
$$

for $M>0$ and large enough $N$. After division by $N^5$ all but
the first term vanish.

For a gauge insertion with $|F|\le M$, the vacuum is a positive
measure. With $L$ as above, replacing $\Delta T$ by $\Delta T_L$
in the normalized expression costs at most
$M^2(e^{2N^{-p}}-1)$. The ratio of the two probability densities
lies between $e^{-2N^{-p}}$ and $e^{2N^{-p}}$. Choosing $p$ larger
than the growth exponent of $M^2$ leaves a vanishing error with
strip width bounded by a constant times $\log N$.
For a gluino word the vacuum can vanish while its insertion is
nonzero. This last replacement would require an absolute numerator
estimate. The boxed inequality with $\Delta T$ needs none.

Finally, for any of these words, subtraction gives exactly

$$
 \langle O\rangle =
 \frac{\langle e^{-u\Delta T}O\rangle}{\langle e^{-u\Delta T}\rangle}-
 \frac{\langle e^{-u\Delta T}O\rangle
       -\langle e^{-u\Delta T}\rangle\langle O\rangle}
      {\langle e^{-u\Delta T}\rangle}.
$$

For Step 5 it would suffice that the positive part of the last
quotient tend to zero for the prescribed physical tests. Distance
from the planes does not give this estimate by itself. The
[flat holonomies](reflection.md#a-scalar-that-cannot-be-removed-by-the-same-argument)
already give $\Delta T>0$ on the mixed gluing. The full physical
claim remains open.
