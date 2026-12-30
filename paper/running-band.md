# A uniform bound for the running free projection

[November (118.5)–(118.7), pp. 947–950](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=947) · [Bare operator](regulator.md) · [Locality](locality.md) · [Transfer](transfer.md)

The graph of the occupied space has a pole at zero momentum. The
orthogonal projection onto that space has a uniform analytic extension
through the pole. The radius below is independent of the accumulated
odd blocking ratio $M$. The same argument gives a comparison projection
for adjoint color. An identification of that comparison projection with
an interacting coarse covariance would require a further estimate.

## The real bound

Use the source momentum cube $[-\pi,\pi]^4$ and $l_\mu=1-\cos q_\mu$.
For the shifted Wilson scalar $k$ and the positive free energy $\omega$,

$$
k(q)=-1+\sum_{\substack{\mu\\\text{axes}}}l_\mu,\qquad
\omega(q)^2=k(q)^2+\sum_{\substack{\mu\\\text{axes}}}\sin^2 q_\mu
=1+2\sum_{\substack{\mu<\nu\\\text{axis pairs}}}l_\mu l_\nu .
$$

On the real cube $\omega\ge1$. Concavity of sine between zero and
$\pi/2$ therefore gives, in Euclidean norm,

$$
\omega(q)+k(q)\ge
\sum_{\substack{\mu\\\text{axes}}}2\sin^2(q_\mu/2)
\ge\frac{2}{\pi^2}|q|^2 .
$$

The square root with positive real part is analytic in a fixed complex
neighborhood of the real torus by compactness and the first identity.
There the second derivatives of $\omega+k$ are bounded on a smaller
closed strip. For real $x,y$ in that strip, the derivative in direction
$\mathrm i y$ at $x$ is purely imaginary. Taylor's formula with integral
remainder gives a single $C\ge1$ such that

$$
\operatorname{Re}(\omega+k)(x+\mathrm i y)
\ge \frac{2}{\pi^2}\operatorname{dist}(x,2\pi\mathbb Z^4)^2-C|y|^2 .
$$

Take $q_\ell=(p+2\pi\ell)/M$ with each integer label $\ell_\mu$
between $-(M-1)/2$ and $(M-1)/2$. These are the fine momenta folding
to the same coarse momentum. For $\ell\ne0$ the norm of
$\operatorname{Re}q_\ell$ is at least $\pi/M$ in the principal cube.
To have open neighborhoods at its faces, allow
$|\operatorname{Re}p_\mu|\le\pi+\pi/4$. The distance to the nearest
multiple of $2\pi$ is still at least $3\pi/(4M)$ for a nonzero label.
Choose $C|\operatorname{Im}p|^2<1/4$. The real denominator is then
bounded below by the squared distance divided by $\pi^2$. The sine
numerator is bounded by a constant times this distance, since the
imaginary part is at most $|\operatorname{Im}p|/M$. This proves a
uniform bound on every noncentral vector

$$
\frac{\sin q_\ell}{M(\omega(q_\ell)+k(q_\ell))} .
$$

## Summing the noncentral terms

The Fourier transform $h_M$ of the uniform centered cell is given by

$$
h_M(q)=M^{-4}\sum_{\substack{r\in\{-(M-1)/2,\ldots,(M-1)/2\}^4\\
\text{cell offsets}}} e^{\mathrm i q\cdot r}
=\prod_{\substack{\mu\\\text{axes}}}
\frac{\sin(Mq_\mu/2)}{M\sin(q_\mu/2)} .
$$

At removable zeros use the finite sum. Each numerator on the aliases
has modulus $|\sin(p_\mu/2)|$. For $\ell_\mu\ne0$, in the original
cube the denominator has modulus at least $2|\ell_\mu|-1$ by the real
sine bound and $|\sin(s+\mathrm i t)|^2=\sin^2 s+\sinh^2 t$. On the
enlarged cube one can use $2|\ell_\mu|-5/4$ by the same distance
argument. For $\ell_\mu=0$ use the finite one-dimensional average,
bounded by $\exp(|\operatorname{Im}p_\mu|/2)$. Thus on a common strip

$$
|h_M(q_\ell)|^8\le C'
\prod_{\substack{\mu\\\text{axes}}}(1+|\ell_\mu|)^{-8}
$$

with $C'$ independent of $M$. The right side is summable on
$\mathbb Z^4$. The terms with $\ell\ne0$ in (118.5) therefore have a
uniformly bounded sum $u$ with uniformly bounded derivatives on a smaller
strip, by the Cauchy integral formula. This step would also work with a
square in place of the eighth power, since the one-dimensional series
with exponent two converges. It would change the resulting function.

## Canceling the pole

Use $q=p/M$ for the central momentum. In this section $D$ is the
scalar denominator from (118.5). The source quantities are

$$
\begin{aligned}
A&=h_M(q)^8,\qquad d=M\sin q,\qquad D=M^2(\omega(q)+k(q)),\\
v_M&=u+Ad/D,\qquad
d^2=D(\omega(q)-k(q)),\\
H&=D(1+u^2)+2A\,d\cdot u+A^2(\omega(q)-k(q)).
\end{aligned}
$$

The dot and squares on complex vectors use the bilinear continuation of
the Euclidean product. Since $\omega+k$ and its first derivative vanish
at the origin, its second derivative bound along the segment to $q$
bounds $|D|$ by a constant times $|p|^2$. Also $|d|$ is bounded by a
constant times $|p|$. Thus $A,d,D,H$ and their first derivatives are
uniformly bounded on another smaller strip. The identity for $d^2$
gives

$$
\frac{1}{1+v_M^2}=\frac{D}{H},
\qquad
\frac{v_M}{1+v_M^2}=\frac{Du+Ad}{H}.
$$

At $p=0$, $D=d=0$, $A=1$ and $H=2$. If $K\ge1$ bounds the norm of the
first derivative of $H$, for $|p|\le1/K$ we get $|H|\ge1$. On the rest
of the real cube $H=D(1+v_M^2)\ge D\ge2/(\pi^2 K^2)$.
Moving a sufficiently small fixed distance in the imaginary directions
preserves half the smaller lower bound. Thus both fractions extend
holomorphically and remain bounded, uniformly in $M$.

For the source chirality $\gamma_*$ and the Euclidean gamma matrices,
the free projector in (118.5) has

$$
2\Pi_M-1=\gamma_*
\frac{1-v_M^2+2\mathrm i\sum_{\substack{\mu\\\text{axes}}}\gamma_\mu v_{M,\mu}}
{1+v_M^2}.
$$

The two continued fractions give $\Pi_M(0)=(1-\gamma_*)/2$. At real
momentum $2\Pi_M-1$ is Hermitian. Squaring gives the numerator
$(1-v_M^2)^2+4v_M^2=(1+v_M^2)^2$. At $M=1$ the fractions are
$(\omega+k)/(2\omega)$ and $\sin p/(2\omega)$, which reproduce the
bare Wilson band. Relabeling the aliases proves periodicity. Moving the
Fourier contours by a fixed width with the signs of each displacement
gives constants $c,\alpha>0$ independent of $M$ for the Fourier blocks
$k_M(r)$,

$$
\|k_M(r)\|\le c e^{-\alpha |r|_1},
\qquad
\sup_M\sum_{\substack{r\in\mathbb Z^4\\\text{displacements}}}
(1+|r|_1)^j e^{\alpha |r|_1/2}\|k_M(r)\|<\infty
\quad(j=0,1,2,\ldots).
$$

## Inserting parallel transport

For $M>1$ the source weights each coefficient by the mean of its
coordinate-order transports, with winding sign. Call the resulting
operator $K_M$. Reversing an order is a bijection of the orders, so
$k_M(-r)=k_M(r)^\dagger$ implies $K_M^\dagger=K_M$. Thus the
$A_M=K_M+K_M^\dagger-1$ of (118.6) is the transported version of
$2\Pi_M-1$. Denote the latter's Fourier coefficients by $a_M(r)$.

To multiply two paths of displacements $r,s$, sort the concatenated
walk by axis and cancel adjacent inverse pairs. Do the same for the
direct path with displacement $r+s$. Both arrive at the same ordered
walk. The total lengths before sorting add to at most
$4(|r|_1+|s|_1)$ in gauge links. Each adjacent interchange costs at
most the **represented** plaquette bound $\eta$, and opposite
longitudinal steps cancel exactly. The lifted endpoints give equal
seam signs. Replacing every concatenation by the same direct path for
its displacement leaves exactly the identity by the free convolution.
Hence the row and column sums, and therefore the operator norm, obey

$$
\|A_M^2-1\|\le16\eta
\sum_{\substack{r,s\in\mathbb Z^4\\\text{displacement pairs}}}
(|r|_1+|s|_1)^2\|a_M(r)\|\|a_M(s)\|.
$$

The supremum of the sum is finite by the preceding bound. A single
sufficiently small $\eta$ makes the right side at most $1/2$. In
doublet units the adjoint costs a factor two, as in the [bare
calculation](regulator.md). Each path has at most $1+2|r|_1$ sites
and differentiation of any fixed order costs a polynomial in its
length. Thus the transported kernels have the three support sums.
The [inverse argument](locality.md) on a single contour enclosing the
positive spectrum proves the same bounds for $P_M$, the positive
spectral projection of $A_M$, uniformly in $M$ and the period.

## The pairing estimate in Lemma 118.4

Use the spin matrix $J_{\rm spin}$ intertwining the conjugated gamma
matrices with the original ones. In the draft it is `realForm`,
not the matrix multiplying $D$ in the action. Reversing the sign of
the momentum permutes the aliases with opposite signs and gives
$v_M(-p)=-v_M(p)$. Complex conjugation reverses the sign of
$\mathrm i$ as well. Thus the bars printed on p. 949 give precisely

$$
\Pi_M(p)J_{\rm spin}=J_{\rm spin}\overline{\Pi_M(-p)},\qquad
k_M(r)J_{\rm spin}=J_{\rm spin}\overline{k_M(r)} .
$$

For the source color pairing $C_a$ built with the
[unit-vector matrix (116.9)](november.md), let $c_{\rm pair}$ be a
Lipschitz bound on the unit sphere and $\|\nabla_{U_*}a\|_\infty$
the largest transported difference along a gauge link. Commuting
the pairing through a path leaves only its endpoint difference by
equivariance. Telescoping the $2|r|_1$ link differences and using
row and column sums proves (118.7),

$$
\|K_M C_a-C_a\overline{K_M}\|
\le 2c_{\rm pair}\|\nabla_{U_*}a\|_\infty
\sum_{\substack{r\in\mathbb Z^4\\\text{displacements}}}|r|_1\|k_M(r)\|.
$$

To pass to the projection, for Hermitian $A_M$ with gap $m=1/\sqrt2$
use the scalar integral of $(x-\mathrm i t)^{-1}$ from $-R$ to $R$.
It tends to $\pi\operatorname{sign}x$. In the difference of the two
resolvents the integrand is bounded by
$\|A_M C_a-C_a\overline{A_M}\|/(m^2+t^2)$. It follows that

$$
\|P_M C_a-C_a\overline{P_M}\|
\le\frac{1}{2m}\|A_M C_a-C_a\overline{A_M}\|
\le\sqrt2\,\|K_M C_a-C_a\overline{K_M}\|.
$$

The bare case uses $H_W$ in the same integral and its finite stencil.
Choosing the transported variation small enough gives $1/3$ for all
$M$. For $P=P_M$ and $Q=1-P$, (117.5) retains
$D(C_a)=P C_a\bar P+Q C_a\bar Q$. Its omitted blocks have the same
norm in combination as $P C_a-C_a\bar P$, by changing a sign on
one output summand. Unitarity of $C_a$ gives
$\|D(C_a)^{-1}\|\le(1-1/3)^{-1}=3/2$.

For adjoint SU(2) every transport is real in the Pauli basis. Take the
spin pairing tensored with the color identity. Each path, including
its real winding sign, intertwines conjugation exactly. The projection
error is zero and the compressed pairing is unitary. This argument
checks the uniform projection and compression estimates. The global
SU(5) phase construction following (117.8) requires additional geometric
arguments. The [real adjoint Pfaffian](sources.md) uses a direct sign
proof independent of that construction.
