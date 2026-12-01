# Exact positive-transfer obstruction for the native free gauge family

This calculation concerns the gauge action in n1/gauge_block.md at commit
28125645cc2bddb0dd1553714eef54a1ef6475e2. It tests its native transverse
link covariance. It does not assume a positive interacting measure, nor
claim that a finite-spacing obstruction rules out a continuum limit.

## 1. The reconstruction on a temporal momentum axis

Use the lattice spacing of the native calculation, equal to one. Choose
temporal momentum $k=(k_0,0,0,0)$ and a link polarization in a spatial
direction $\nu\ne0$. Craig's weight is

$$
 \kappa=b*b*b*\beta,\qquad
 b=\mathbf1_{[-1/2,1/2]},\qquad
 \int\beta(t)\,\mathrm dt=1,
 \quad\beta(t)=\beta(-t)\ge0,
 \quad\operatorname{supp}\beta=[-1/8,1/8].
$$

The product weights already used in the repository obey
$\sum_i\rho_i(y)=1$ and $\sum_i i^\mu\rho_i(y)=y^\mu$.
One proof of the second identity starts with the hat function $b*b$,
which reproduces linear functions, then convolves with the even probability
density $b*\beta$. [Craig, equations (137)--(140)](https://arxiv.org/html/2610.09093v1#A1)

Let the transverse link variation at vertex $i$ be
$e^{\mathrm ik_0i^0}A_\nu$. At first order its short transporter is
the identity plus

$$
 a_{ij}=\frac{j^\nu-i^\nu}{2}
      (e^{\mathrm ik_0i^0}+e^{\mathrm ik_0j^0})A_\nu .
$$

Exactly twelve of the twenty-four coordinate-order paths perform the time
run before the $\nu$ run. The other twelve perform it after. Polar
normalization does not change this first-order anti-Hermitian variation.
The real adjoint block has zero trace connection.

The flat orthonormal frame has blocks $\phi_i\mathbf1$. Its first
variation in the frame with zero internal rotation is

$$
 \delta w_i=\phi_i\sum_j\rho_j a_{ij},\qquad
 \sum_i\phi_i\delta w_i=\sum_{ij}\rho_i\rho_j a_{ij}=0.
$$

The second equality follows from $a_{ji}=-a_{ij}$. Differentiating
the orthonormal eigenframe equation verifies the first equality; it is
also the flat-frame linearization of Craig's equations (146)--(152).
The connection variation is therefore

$$
 \delta\nabla^0_\mu(y)=
 \sum_{ij}\rho_i(y)\,\partial_\mu\rho_j(y)\,a_{ij}.
$$

The first-moment identities evaluate this expression completely:

$$
 \delta\nabla^0_\nu(y)
   =\sum_{n\in\mathbb Z}\kappa(y^0-n)e^{\mathrm ik_0n}A_\nu,
 \qquad
 \delta\nabla^0_\mu(y)=0\quad(\mu\ne\nu).
$$

For example, the two terms in $a_{ij}$ each contribute half of the
displayed $\nu$ component. In the temporal component, summing the
factor $j^\nu-i^\nu$ against the independent spatial weights gives
zero. The remaining components vanish by the same product-weight identity.

Consequently all spatial reciprocal images vanish. At temporal image

$$
 p=k_0+2\pi n,
 \qquad J_n(k_0)=\left(\frac{2\sin(p/2)}p\right)^3\widehat\beta(p),
 \qquad\widehat\beta(p)=\int e^{-\mathrm ipt}\beta(t)\,\mathrm dt .
$$

This is the native link-to-continuum symbol, before any nonlocal change
of the measured link field.

## 2. The complete image formula and exact Taylor coefficients

Write $x=4\sin^2(k_0/2)$. The native scalar block gives $L_s=x$
exactly on this axis. Allow a coefficient $\tau\ge0$ in front of
the second term of the gauge action; the repository chooses $\tau=1$.
The transverse link Hessian is exactly

$$
 H_g(k_0)=\sum_{n\in\mathbb Z}
   p^2\left(\frac{2\sin(p/2)}p\right)^6\widehat\beta(p)^2
   \left(3\frac{x^4}{p^8}-2\frac{x^6}{p^{12}}\right)^2
   +\tau x^3.
$$

The zero-image term divided by $x$ equals

$$
 \left(\frac{x}{k_0^2}\right)^{10}
 \left[3-2\left(\frac{x}{k_0^2}\right)^2\right]^2
 \widehat\beta(k_0)^2.
$$

Every nonzero image contains the factor $x^{11}$ before division by
$x$. Its remaining coefficient is analytic near $k_0=0$; the series
and its derivatives converge normally there. Thus the nonzero images
cannot change any of the covariance coefficients computed below.

For $j=1,2,3$, the even moments are
$m_{2j}=\int t^{2j}\beta(t)\,\mathrm dt$. They obey

$$
 0\le m_2\le\frac1{64},\qquad
 0\le m_4\le\frac1{64^2},\qquad
 0\le m_6\le\frac1{64^3}.
$$

The inverse Hessian $C(x)=H_g(k_0)^{-1}$ has residue one at its
massless pole. Its regular part is analytic at zero. Denote its first
three Taylor coefficients by $c_0,c_1,c_2$; explicitly,

$$
 c_j=\left.\frac1{j!}\frac{\mathrm d^j}{\mathrm dx^j}
               \left(C(x)-\frac1x\right)\right|_{x=0}.
$$

Using $k_0^2=4\arcsin^2(\sqrt x/2)$, exact differentiation gives

$$
\begin{aligned}
 c_0={}&m_2+\frac16,\\
 c_1={}&\frac{47}{240}+\frac{m_2}4+\frac{3m_2^2}4
              -\frac{m_4}{12}-\tau,\\
 c_2={}&\frac{11}{630}+\frac{53m_2}{240}+\frac{m_2^2}4
       +\frac{m_2^3}2-\frac{m_2m_4}8-\frac{m_4}{36}
       +\frac{m_6}{360}-\left(2m_2+\frac13\right)\tau.
\end{aligned}
$$

No numerical moment values are used. Eliminating the arbitrary stabilizer
coefficient gives

$$
\begin{aligned}
 c_2-2\left(m_2+\frac16\right)c_1
 &=-\frac{241}{5040}-\frac{61m_2}{240}
       -\frac{m_2^2}2-m_2^3+\frac{m_2m_4}{24}+\frac{m_6}{360}\\
 &\le-\frac{241}{5040}+\frac1{24\,64^3}+\frac1{360\,64^3}\\
 &=-\frac{394853}{8257536}<0.
\end{aligned}
$$

For the native coefficient $\tau=1$, one can already use

$$
 c_2\le-\frac{199}{630}+\frac1{4\,64^2}
                     +\frac1{2\,64^3}+\frac1{360\,64^3}
       =-\frac{69541679}{220200960}<0.
$$

## 3. What the coefficient signs exclude

A scalar covariance arising from a positive one-step time translation
operator has, with $x=4\sin^2(k_0/2)$, a nonnegative spectral
representation. After separating the residue-one massless pole and an
allowed constant contact term, that representation reads

$$
 C(x)=\frac1x+\text{constant}+
        \int_{s>0}\frac{\mathrm d\rho(s)}{x+s},
 \qquad \rho\ge0.
$$

To see the lattice denominator, a positive transfer eigenvalue
$0<t<1$ contributes

$$
 \sum_{n\in\mathbb Z}t^{|n|}e^{\mathrm ik_0n}
 =\frac{1-t^2}{1-2t\cos k_0+t^2}
 =\frac{(1-t^2)/t}{x+(1-t)^2/t}.
$$

If the regular part is analytic at zero, differentiation or monotone
limits of the spectral integrals require $c_1\le0$ and $c_2\ge0$.
The exact bound above rules these out simultaneously for every
$\tau\ge0$: either $c_1>0$, or $c_1\le0$ forces $c_2<0$.

**Proved conclusion:** the native transverse-axis covariance has no such
positive-transfer spectral representation, for any coefficient of the
existing positive stabilizer. Changing that coefficient cannot repair it.

The test concerns a free transverse link covariance. Its zero-spatial-
momentum massless pole requires an infrared prescription; the result
excludes the displayed spectral representation of the analytic inverse
Hessian, not by itself a finite-volume physical Hilbert-space theorem.
A full interacting, gauge-invariant reflection counterexample would
require the corresponding allowed observable algebra. Reflection across
only one class of lattice planes can permit negative transfer eigenvalues;
the hypothesis here is a positive one-step operator, as obtained from the
usual compatible site and link reflections. Temporal derivative contact
terms beyond a constant would change the test and do not describe a
native single-time link observable.

Finally, cutoff violations can disappear in a continuum limit. This
calculation identifies an obstacle to proving positivity directly at the
native cutoff, not an obstruction to existence of the target theory.

## Verification and independent review

Run the Python program native_transfer.py in this directory. It uses exact
rational polynomial inversion, all twenty-four coordinate orders, and
the moment support bounds. The reconstruction derivation and the complete
coefficient elimination were separately checked by the positivity reviewer;
their signed review is recorded in independent_review.md.
