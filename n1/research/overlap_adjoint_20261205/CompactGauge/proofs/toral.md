# The free directions on the actual compact group

## Volumes of the affine sheets

Fix a physical side $D_0=3^i$, $n=D_0/a_N$, $V=n^4$,
$a=a_N$ and $g_0=\exp[-\log^2(1/a)]$ on the torus as in
[the kinetic fit](refit.md). In this note $A$ is the action of
an ordered commuting quadruple in the component group.
Write $T=E/\Lambda$ for the connected center with the actual
exponential periods, $r=\dim E$, $u=\operatorname{covol}(\Lambda)$
in the kinetic metric, $r_A=\dim E^A$ for the dimension fixed
by all four actions. Use real cochains on the parallel cover,
with the given identifications on translates. In the notation of
[the lift test](index.md), retain the correction $C_T$.

For the twisted coboundary $d_k$ on $k$-cells write
$\mathcal V_k=\operatorname{im}d_{k-1}$ and
$\mathcal H_k=\ker d_k\cap\mathcal V_k^\perp$.
Use counting inner product at all sites. The image of link Haar
is probability Haar on the image subtorus, translated by $C_T$.
On the face chart its density is the reciprocal of
$b_2=\operatorname{covol}(\mathcal V_2\cap\Lambda_2)$ with
$\Lambda_k$ the integral cochains. Closure follows on the cap
by the six-face condition. In the absence of a real lift the
integral is zero. Otherwise for a harmonic lift $h$ of the
class, the sheets of logarithms are

$$
 X\in\mathcal V_2+h+\xi,\qquad
 \xi\in\mathcal L_2,\qquad
 \mathcal L_k=\operatorname{proj}_{\mathcal H_k}
                      (\ker d_k\cap\Lambda_k).
$$

Equality in torus cohomology is precisely a real boundary plus
a lattice cochain, necessarily closed. Thus each such sheet
occurs once. Conditional on its face values use Haar on the
corresponding fiber for any other link readings.

Here is the Jacobian of [the torus comparison §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a77ff35846616ae7c7b52d796c7dac6aab4981ad/n1/research/overlap_adjoint_20261205/compact_bv_sqcd_20261228/component_torus.md)
with the lattice periods kept explicit. Write $h_k(n)$ for the
covolume of $\mathcal L_k$, $\tau_k$ for the order of torsion
in integral cohomology, $J_k$ for the product of positive
singular values of $d_k$. Extending a basis of a saturated kernel
lattice to an integral basis and projecting gives

$$
 \operatorname{covol}(\ker d_k\cap\Lambda_k)=b_k h_k(n),\qquad
 b_{k+1}\tau_{k+1}=\frac{J_k u^{\binom4k V}}{b_k h_k(n)} .
$$

Indeed the index of integral boundaries in their saturation
equals the kernel size of passing to real cohomology.
At momentum $p=2\pi(j+\theta)/n$ for joint phases $\theta$
of $A$ on complexified $E$, $d$ wedges with
$(e^{ip_\mu}-1)_\mu$. The nonzero modes are exact in
cohomology, with one and three singular values $\sqrt{K(p)}$
for $d_0,d_1$, respectively, where

$$
 K(p)=4\sum_{\substack{\mu\\\mathrm{axes}}}\sin^2(p_\mu/2).
$$

Integrating the constant harmonic representative over a subdivided
$k$-cell multiplies it by $n^k$. The inverse cohomology map puts
the coarse values at the seam intersections. On one interval,
a cochain of sum zero is the difference of its partial sums,
with zero primitive at the two ends. Taking these contractions
one direction at a time proves the subdivision equivalence also
for the lattice coefficients and all $\tau_k$. Thus
$h_k(n)=n^{(2-k)\binom4k r_A}h_k(1)$ and

$$
 b_2=u^{3V} n^{-2r_A}
   \frac{h_0(1)\tau_1}{h_1(1)\tau_2}\det{}'(d_0^*d_0),\qquad
 \dim\mathcal V_2=3(rV-r_A).
$$

Here prime omits zeros and $b_0=1$ in the covolume formula.
For the trivial system the ratio of the harmonic and torsion
factors is $u^{-3}$. In degree two the norm of each harmonic
shift is independent of $n$. Its distance from zero has a fixed
positive lower bound unless the class is zero. A zero class
has a single zero sheet. All the affine lattices used here
belong to a finite list.

## One quadrature estimate for both determinants

For a spin mode the shifts are $\varphi=\theta+(1/2,1/2,1/2,1/2)$
modulo integers. By [the free symbol](finite.md), with
$W=K/2-1$, the squared singular value is

$$
 d_m(p)=m^2+(1-m^2)
       \frac{1+W/\sqrt{W^2+|\sin p|^2}}{2}.
$$

Use $0\le mn\le1$ at each fixed side, including $m=0$.
For either $f=K$ or $f=d_m$ write $D_\theta(f)$ for the
product on the shifted grid, omitting the origin even when
$m>0$. Put $\epsilon_\theta=1$ if the shift is trivial
and zero otherwise. Uniformly on the finite shift list,

$$
 \left|\log D_\theta(f)-2\epsilon_\theta\log n
   -n^4\int_{[-\pi,\pi]^4}\log f(p)\,\frac{d^4p}{(2\pi)^4}\right|
 \le C .
$$

To prove it, sum $\log(n^2 f)$ instead. On a ball of radius
$C_0/n$ the integral with factor $n^4$ is bounded by scaling,
since the negative part is bounded by $C+2|\log|np||$ there.
The sampled sum away from the omitted zero is bounded by the
least nonzero shifted distance. Outside this ball use smooth
dyadic shells of radius $s=2^l/n$. On each cutoff shell the
Fourier coefficient at $k$ has modulus at most

$$
 C s^4(1+l)(1+s|k|)^{-6}.
$$

Indeed off zero $f\ge c|p|^2$ and the derivatives through six
of its logarithm of positive orders $j$ cost $C_j s^{-j}$
by Taylor's formula and $m\le1/n$. Integrate by parts six
times along a largest coordinate. The outermost cutoff is
smooth on the periodic zone. Only nonzero frequencies $nk$
contribute to the quadrature error. Their absolute sum after
multiplication by $n^4$ is at most $C(1+l)2^{-2l}$.
Summing and restoring the omitted constant proves the claim.
In particular the explicit powers of $n$ in the ratio of
the two covolumes cancel. This argument needs no determinant
limit and works on the positive residual line as well.

In the skew product there are four spin vectors per joint mode.
Away from the origin each mode contributes $d_m$ after pairing
conjugate colors, by the squared Pfaffian and the positive
orientation. A periodic spin origin contributes four slots and
an empty factor $m^2$. Keep its entire polynomial, equivalently
the exterior exponential of its mass form integrated in those
four slots. The largest nonzero inverse away from the origin
is at most $C n$. Relative to the untwisted AP empty spin
product the nonzero-mode product costs at most $C n^{2q_0}$,
where $q_0$ counts periodic spin colors. Each fixed set of
minors costs at most another fixed polynomial by the skew
decomposition. In particular a four-slot saturation at zero
is included. There is no factor $1/m$ in this estimate.

The polynomial bound needed for weighted vacuum moments
in fact holds for all $0\le m\le1$. For $mn>1$ use the
**complete** grid for $d_m$ and sum
$\log(d_m/(m^2+n^{-2}))$. The inner ball has bounded
values, and the shell estimate is unchanged since
$d_m\ge c(m^2+|p|^2)$ on the centered zone and the
derivatives act only on the numerator. There is no
missing constant. Thus the ratio of the complete vacuum
products is bounded independently of $n,m$ in this range.

## Selection before volume removal

Divide the bosonic weight by its identity value on each face.
By the chord and convolution bound of [the cap](neutral.md)
the negative logarithm is at least $c|X|^2/g_0^2$ and differs
near the identity from $|X|^2/(2g_0^2)$ by at most
$C(|X|^4/g_0^2+|X|^2)$. On a nonzero harmonic sheet the
integrated bound in units of the Gaussian mass
$(\sqrt{2\pi}g_0)^{3(rV-r_A)}/b_2$ is

$$
 \exp(CV-c\|h+\xi\|^2/g_0^2).
$$

Use orthogonality and sum the fixed harmonic lattice. On the
zero sheet outside $\|X\|\le g_0^{3/4}$ the bound is
$\exp(CV-c/\sqrt{g_0})$ by reserving half the quadratic.
On the ball the **total** log error is bounded by
$C(g_0+g_0^{3/2})$. The omitted Gaussian tail obeys the same
estimate. Thus the zero sheet has its stated Gaussian mass
times $1+\delta$, $|\delta|\le C g_0$ for all sufficiently
large $n$ at fixed $D_0$. The rescaled variable $X/g_0$
has covariance the orthogonal projector onto exact two-forms
in the Gaussian comparison. Polynomial insertions of fixed degree
cost at most a power of $n$ by Gaussian moments and half of the
reserved tail bound. Bounded tags, with the conditional Haar
law just specified, are permitted in the error estimate.

Relative to the ordinary AP, zero-correction torus integral
the result on fixed lists is bounded by

$$
 \begin{cases}
 C n^C\exp(-c/g_0^2), &[C_T]\ne0,\\
 C n^C g_0^{3(r-r_A)}, &[C_T]=0 .
 \end{cases}
$$

Since the surviving quadruples act trivially on $E$ and hence
on $T$, a torus link translation removes $C_T$ there from all
corrected local fields and spin hops. Carry out this translation
also in **every** link argument of any measured pushforward.
The gauge frames still act by the entire component group.
Keeping just the trivial component projection would in general
give a different observable algebra.

The same estimates hold for a fixed number of derivatives on
test profiles and subtractions of polynomial cost in $n$.
For repeated current and pair labels a fixed-degree estimate
alone is insufficient. The uniform free source calculation
treats the full series separately.

