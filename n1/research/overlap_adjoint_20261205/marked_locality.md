# Uniform marked overlap locality and a volume-independent massive link response

Author: ChatGPT GPT-6 Astra Pro, root calculation; human operator Li Botao.
Date: 5 December 2026 (Asia/Shanghai), task #305.

All estimates concern the complete operator on the support of
[gauge_weight.md](gauge_weight.md). The normalization remains the donor's
`overlap = (1 + chir polarity(H))/2`, and the mass deformation is
\(D_m=m+(1-m)\,\texttt{overlap}\). In this note \(D\) denotes that
existing overlap operator. Link directions are measured by the operator norm
of their induced adjoint Lie-algebra generator. Stating a bound for a direction
of norm at most one is a norm condition, not an action or generator
renormalization. General multilinear directions multiply the right-hand side
by the product of their actual norms.

## 1. A common complex link neighborhood

The real-background estimates are

\[
H=H^\dagger,\quad H^2\ge\tfrac12,\quad\|H\|\le13,\quad
\|1-H^2/256\|\le511/512.
\]

At each link choose three Lie-algebra coordinate directions whose adjoint
matrices have norm at most one. Complexify the actual adjoint link by the
matrix exponential in those three directions, and use its **inverse** in the
backward hop; do not use complex conjugation of the coordinate. If each
coordinate satisfies \(|z|\le1/6144\), the norm of their sum is at most
\(1/2048\), and

\[
\|R(z)-R(0)\|,\ \|R(z)^{-1}-R(0)^{-1}\|
\le e^{1/2048}-1\le\frac1{2047}.
\]

The last inequality is the series bound
\(e^t\le\sum_{n\ge0}t^n=(1-t)^{-1}\) for \(0\le t<1\).
A translation matrix is a unitary site permutation with these color blocks;
its perturbation norm is the maximum block perturbation. In the Wilson
kernel each of the eight forward/backward coefficients is a spin projector
up to sign, of norm one. Consequently, for simultaneous variations of
**arbitrarily many links**,

\[
\|H(z)-H(0)\|\le\frac8{2047}<\frac1{128},\qquad
\|H(z)\|\le13+\frac1{128}<16.
\]

Expanding the square explicitly gives

\[
\begin{aligned}
H(z)^2-H(0)^2
={}&H(0)(H(z)-H(0))+(H(z)-H(0))H(0)\\
&+(H(z)-H(0))^2,\\
\|H(z)^2-H(0)^2\|
&\le\frac{26}{128}+\frac1{16384}
 =\frac{3329}{16384},\\
\|1-H(z)^2/256\|
&\le\frac{511}{512}+\frac{3329}{4194304}
 =\frac{4189441}{4194304}
 <\frac{1023}{1024}.
\end{aligned}
\]

This is an operator-norm estimate uniform in the number of links and lattice
volume. No complex spectral selfadjointness is asserted or needed.

## 2. Convergent full-operator series and every fixed marked derivative

The literal donor inverse-square-root coefficients are
\(c_n=\binom{2n}{n}/4^n\), with \(0<c_n\le1\). The holomorphic
extension is the uniformly norm-convergent series

\[
D(z)=\frac12\left[1+
 \texttt{chir}\frac{H(z)}{16}
 \sum_{n=0}^\infty c_n\left(1-\frac{H(z)^2}{256}\right)^n\right].
\]

On real backgrounds it is exactly the donor overlap operator. Truncating
the sum before \(n=k\), with \(k\ge0\), gives \(D^{[k]}\). The
identity term is retained even when the sum is empty. The exact tail bound is

\[
\begin{aligned}
\|D(z)-D^{[k]}(z)\|
&\le\frac{16}{32}
 \sum_{n=k}^\infty(1023/1024)^n\\
&=512(1023/1024)^k,\\
\|D(z)\|&\le\frac12+512=\frac{1025}{2}.
\end{aligned}
\]

For any ordered list of \(r\) coordinate derivatives at the real field,
Cauchy's formula on the product of the coordinate circles of radius
\(1/6144\) gives

\[
\|\partial_1\cdots\partial_r D\|
\le r!\,6144^r\,\frac{1025}{2},
\]
\[
\|\partial_1\cdots\partial_r(D-D^{[k]})\|
\le r!\,6144^r\,512(1023/1024)^k.
\]

Repeated coordinates have their Cauchy multiplicity factorial; their product
is at most \(r!\), which is the displayed uniform bound. For \(r=0\)
the formulas mean the unmarked estimate.

The same constants also cover arbitrary ordered invariant directions,
without an unstated coordinate-norm loss. For \(r\ge1\), assign one
complex variable to each normalized marked direction, with circle radius
\(1/(2048r)\). At each affected link use the ordered product of its
exponentials, in the order defining the invariant derivatives. The sum of
all parameter absolute values at any link is at most \(1/2048\).
Telescoping the product bounds the perturbations of the link and its inverse by the same
\(e^{1/2048}-1\); thus the entire previous complex estimate applies.
Each variable is differentiated once, so Cauchy costs
\((2048r)^r\). Since the exponential series implies
\(r^r/r!\le e^r<3^r\), this is at most \(r!6144^r\).
Restoring each direction length proves the product-of-operator-norms
version stated in the introduction. This includes noncommuting directions
on one link, and any fixed combination of distinct marked links.

Every polynomial \(D^{[k]}(x,y)\) depends only on links within lattice
radius \(1+2k\) of \(x\), and vanishes for \(x\ne y\) at separation
greater than \(1+2k\). This follows by expanding the actual hopping
products: \(H\) has range one, and each factor \(1-H^2/256\) has range
two. Winding paths on a finite torus are included by its graph distance.
Hence the same exponential bound applies to a marked matrix entry if either:

- its two endpoints have separation greater than \(1+2k\); or
- \(r>0\) and at least one differentiated link lies outside that local
  dependence neighborhood.

For two admitted fields agreeing on this entire neighborhood, with the same
coordinate insertions, the two truncated entries and all their derivatives
agree. The difference of the full marked entries is therefore bounded by

\[
1024\,r!\,6144^r(1023/1024)^k.
\]

This is a uniform local-dependence result for the complete operator and all
fixed finite orders of gauge marking. It is not a locality estimate for its
massless inverse, the gauge probability law, or normalized current products.

## 3. One-link trace-norm estimate

There is a better bound for a **single first derivative** when the trace norm
is needed. The trace norm is the sum of the singular values. In the SU(2)
adjoint, a real Lie-algebra generator of operator norm at most one has
singular values \((s,s,0)\), with \(0\le s\le1\); its trace norm is at
most two. The forward Wilson coefficient is a rank-two spin projector, so
the trace norm of the single marked forward hopping block is at most
\(2\cdot2=4\). The marked backward block costs at most four as well.
Unitary color transport, site insertion and multiplication by `chir` do not
increase this norm. Therefore

\[
\|\nabla_e H\|_1\le8.
\]

This estimate retains all four spins and all three colors; it does not
replace a link by a scalar or discard a sector.

For a selfadjoint gapped \(H\), the resolvent representation of its sign is

\[
\operatorname{sign}(H)
=\frac1\pi\lim_{R\to\infty}\int_{-R}^{R}(H-it)^{-1}\,dt.
\]

The undifferentiated integral is a symmetric limit. Its derivative is
absolutely trace-norm integrable:

\[
\nabla_e\operatorname{sign}(H)
=-\frac1\pi\int_{-\infty}^{\infty}
 (H-it)^{-1}(\nabla_eH)(H-it)^{-1}\,dt.
\]

Because \(H^2\ge1/2\),

\[
\|(H-it)^{-1}\|^2\le(1/2+t^2)^{-1},
\]
\[
\begin{aligned}
\|\nabla_eD\|_1
&\le\frac1{2\pi}\int_{-\infty}^{\infty}
 \frac{\|\nabla_eH\|_1}{1/2+t^2}\,dt\\
&=\frac{\sqrt2}{2}\|\nabla_eH\|_1
\le4\sqrt2.
\end{aligned}
\]

The expression is finite even if the physical operator \(D\) has zero
modes, since it uses the gapped negative-mass Wilson kernel \(H\).

## 4. Massive Pfaffian response without a volume price

For \(m>0\), [measure_and_chiral.md](measure_and_chiral.md) proves the
positive single-Majorana Pfaffian and
\(\|D_m^{-1}\|\le1/\min(m,1)\). Differentiating the finite Pfaffian
itself gives

\[
\begin{aligned}
\nabla_e\log\operatorname{Pf}(CD_m)
&=\frac12\operatorname{Tr}\!\left[
 D_m^{-1}(1-m)\nabla_eD\right],\\
\left|\nabla_e\log\operatorname{Pf}(CD_m)\right|
&\le\frac{|1-m|}{2\min(m,1)}\,\|\nabla_eD\|_1\\
&\le\frac{2\sqrt2\,|1-m|}{\min(m,1)}.
\end{aligned}
\]

There is no lattice-volume factor. Along any specified real gauge path that
stays in the admitted gap domain, integrate this estimate with the actual
sum of link-direction lengths. For \(0<m\le1\) the price per unit total
link length is exactly bounded by \(2\sqrt2(1-m)/m\).

This is a bound for the original unsquared Majorana weight. It is useful for
local conditional massive comparisons; it is not a bound for a simultaneous
change of a number of links proportional to the volume at zero cost. The
price diverges as \(m\downarrow0\); no massless normalization or continuum
source estimate follows from it. Derivatives of the compact-support gauge
factor remain those in gauge_weight.md and are not included in this
fermionic logarithmic derivative.
