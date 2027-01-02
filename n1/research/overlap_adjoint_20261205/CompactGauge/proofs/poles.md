# The original single and double breaking terms

## Simple directions

Use [the complete breaking](breakings.md) **before** any breaking
contacts, with the original equation self-correction and powers.
In order place an equation at $y$, a breaking at $x$ and a curvature
in plane $p$ at $z$, with corner colors $i,j$ and spin indices
$\alpha,\gamma$ on the first two. Denote this integrated coefficient
by $H_p^{i\alpha,\gamma,j}$ against the terminal and joint tests
of [endpoints.md](endpoints.md). In the spin subscript $\alpha$
is a component label. For the following integral put
$w_i=2\sin(t_i/2)$ and let $L(t)$ be the orthogonal projection onto
$w\wedge\mathbb C^4$ with diagonal multipliers
$\cos(t_r/2)\cos(t_s/2)$ on both sides in plane $(r,s)$.
At zero use zero. With $d\mu=d^4t/(2\pi)^4$ on $[-\pi,\pi]^4$
put

$$
 \begin{aligned}
 b_i&=1-\cos t_i,\qquad
 D_s(t)=\tfrac12\left(1+
 \frac{\sum_{\substack{i\\\mathrm{axes}}} b_i-1}
 {\sqrt{1+2\sum_{\substack{i<j\\\mathrm{axes}}} b_i b_j}}\right),\\
 K_m&=\int [m+(1-m)D_s(t)]L_{pp}(t)\,d\mu ,
 \qquad 0<K_0\le K_m\le\kappa .
 \end{aligned}
$$

The inequalities follow from the free symbol, strictly positive
away from the origin. On a simple direction of the varied orbit,

$$
 a C_{\delta\alpha}H_p^{i\alpha,\gamma,j}
 =-2\delta_{ij}(\gamma^p)^\gamma{}_\delta K_m
       \int h\,dH_{\rm graph}\int\Phi(X,X,X)\,d^4X+o(1)
$$

where $\gamma^p=\gamma_r\gamma_s$ and $H_{\rm graph}$ is the
[component graph probability](paths.md). For orbit-restricted
variations use its color projector. The extra $a$ is a diagnostic
multiplication of the unmodified reading only.

Indeed hit the true slot with $-C^{-1}$ in equation-first order.
There are three signed choices $+,-,+$ inside the cubic. The
remaining two slots contract. The diagnostic power is $a^4$.
Use the polynomial bounds of endpoints.md, paying only polynomial
cost in the possible $x$ at fixed $y$. For the two transports
at $y,z$ of weight $a^2$ each only $y=z$ survives by the pair
estimate. Both rotations are projected together. Averaging the
terminal variables uses separate intervals. Replace the arguments
of the compact smooth test by the common point at error
$O(a\alpha^D)$. The two shifted currents then cancel by reindexing.
For the force term the contraction at $x=y$ is odd under inversion
of all four coordinates around $y$. The four clover leaves
permute and the two end derivatives exchange with a minus.
The spin conjugation by $\mathrm{chir}$ preserves $C$ and
intertwines the Wilson shifts with their transformed versions
after seam moves. All site changes have determinant one. This
argument is for the whole equal-box sea. To apply it to one
copy if components permute, the component frames at the finitely
many cell corners are independent uniform after undoing the
local frame choice. The projected dot in the parallel frame
may specify a copy as a function of these frames. For a fixed
copy the inversion can be based at $y$ with the same labeling
there: the uniform component frames at distinct corners are
independent of the framed bulk, and simultaneous changes of
the base label only permute copies. Equivalently integrate over
based component gauges on the compact lift with the frame at
$y$ held fixed. Terminal graph averages depend only on their
vertex components. Locations $y$ on a fixed vertex set can be
discarded at polynomial times $a^4$ cost. Thus inversion kills
the contraction without assuming inversion invariance of a
single fixed flux term. The cubic costs $C g_0/m=o(1)$ by
the summable marked kernel, one residual inverse, and the
bounded first moment of $Y$.

For the remaining term after charge multiplication the contraction
per diagonal site in a copy of dimension $d_i$ is

$$
 -\frac{2}{d_i}
 \sum_{\substack{x,q,I,J\\\mathrm{sites,\ planes,\ colors}}}
 \mathbb E_m\left[
 Y_q^I(x)Y_p^J(y)
           (\gamma^q D_m(x,y)_{IJ})^\gamma{}_\delta\right].
$$

Displacement tails are exponentially small by the operator kernel
bound and uniform clover second moments. At fixed displacement use
the sign polynomial at fixed range and choose a finite tree frame.
On small faces its kernel differs from the free one times the short
return by a quantity tending uniformly to zero with the chord.
On the remaining fields use the rough estimate times the deterministic
clover cap. Send the spacing to zero, then the chord tolerance to
zero and then the polynomial range to infinity. The displaced dot
from endpoints.md has Fourier phase $e^{it\cdot(x-y)}$ multiplying
$L_{qp}$. This follows by composing the two clover averaging maps
with the shift before the trace-norm comparison and applying the
root-mean-square estimate to their sum. The vector part of the
symbol integrates to zero by inversion, and off-diagonal planes
have different odd sine factors against the even scalar symbol.
This gives exactly $K_m$, uniformly on the joint test ball.

## Center and crossed blocks

For two central probes retain the gauge rotations at both corners
and denote by $\mathcal C_{qp}^{ij}$ the [exact-form covariance](neutral.md)
with those component frames. The corresponding leading term is

$$
 a C_{\delta\alpha}H_p^{i\alpha,\gamma,j}
 =
 -2m\sum_{\substack{q\\\mathrm{planes}}}(\gamma^q)^\gamma{}_\delta
 \int h\,\mathcal C_{qp}^{ij}
        [\,\Phi(Y,Y,Z)\,]\,dH_{\rm graph}+o(m).
$$

This has a diagonal in the equation and breaking only. Both
central legs are physical smears. To see the stronger error,
average the terminal continuous directions as in neutral.md.
The force hit at $y$ pairs with the clover at $z$ by an exact
Haar differentiation, giving $-(g_T/2)\mathcal X_\mu Y_p(z)$
in expectation for $E_\mu(y)/g_T$. In a parallel frame the
derivative of each leaf is the derivative of the same angular
projection times the signed face incidence. Its expectation on
a fixed plane is translation invariant on the cover, conditional
on the harmonic sheet. The signed incidence sums to zero at
constant test. The smooth profile difference costs $O(a)$
and any change of corner across a cell face lies in a strip
of weight $O(a)$ with bounded derivative moments. Thus this
term costs $O(a)$. The current difference costs $O(a)$ by
reindexing the breaking argument and the bounded clover smear
moments. The central spin kernel is free with the fixed
component transitions. On a compact lift its summable kernel
has zero-momentum value $m$, with exponentially small wrap
errors. In replacing $x$ by $y$ in the test its first displacement
moment costs $O(a)$. When relocating the curvature from $x$ to
the $y$ smear, the boundary strips of the cell profiles cost
$O(\sqrt a)$ by the counting norm and the fixed first moment.
Thus the remaining term is $-2m$ times the actual two-clover
reading plus $O(\sqrt a)$, yielding the formula. For unmatched
central and simple blocks the crossing response vanishes at the
diagnostic order: a single simple transport is killed outside
the fixed-vertex neighborhoods by [the one-endpoint test](breakings.md)
and central smears are bounded. With the central breaking alone
its force is centered and its one-clover mean is at most
$C/(g_T N^2)$ as there. These arguments retain the multiplier
through the common component law.

## Two equations and two full breakings

Use a fixed corner direction in one simple copy, a unit spinor
$u$, $v=\gamma^p u$ and $\mathcal Ju=J\bar u$ in the spin
convention of [finite.md](finite.md). Use real smooth bumps
$f,\chi$ in a cell, $\chi=1$ on a neighborhood of the support
of $f$. Let $E_u$ be the equation with $f u^T C$, $B_v$ the
physical breaking with $\chi v^*$ and $F$ the clover of the
same corner color and plane tested with $f$. With terminal
reading one,

$$
 -a^2\operatorname{Re}
  \langle E_u E_{\mathcal Ju} B_v B_{\mathcal Jv}\rangle
 \ \ge\ \frac{4K_m^2}{\kappa}\int f^2-o(1).
$$

At positive mass let $[\,]$ be the conditional normalized
Berezin integral. The left derivative $d_u$ substitutes
$-a^{3/2} f(ay)R_y^T e_i u$ for $\lambda_y$ with color unit
$e_i$, using its tensor product with the spin vector. Write $X(v,u)=a[d_u B_v]$. For $w=\mathcal Ju$,
$A=B_v$, $A'=B_{\mathcal Jv}$, the corrected hits give the
**negative** of the moment of

$$
 d_w d_u(AA')=(d_uA)(d_wA')-(d_wA)(d_uA')
                    +(d_wd_uA)A'+A(d_wd_uA').
$$

The first equation crosses the second. Real adjoint transports
and $\gamma_\mu J=J\bar\gamma_\mu$ give
$X(\mathcal Jv,\mathcal Ju)=\overline{X(v,u)}$ and
$X(\mathcal Jv,u)=-\overline{X(v,\mathcal Ju)}$. This includes
the cubic, since its varied bilinear obeys
$J^TC(\mathcal X D_m)J=\overline{C(\mathcal X D_m)}$ and the
ordered covariance is preserved under simultaneous spin
conjugation. Internal contractions of the first two terms
therefore give $|X(v,u)|^2+|X(v,\mathcal Ju)|^2$ after the
diagnostic multiplication.

For the other terms strip the site powers, leaving $a^4$.
The once-hit cubic matrix has absolute sum $C g_0 a^{-4}$ and
row and column sums $C g_0$ by the exponential marked-kernel
envelope. Thus its Hilbert–Schmidt norm is at most
$C g_0 a^{-2}$. The twice-hit vector has the same norm bound.
The internally contracted cubic vector costs $C g_0 a^{-2}/m$.
The linear vector has root mean squared norm at most $C a^{-2}$
by the operator bound, the one-face second moment and the
bounded log collar derivative moments. The first derivative of
the Wilson real character at identity vanishes, so the scaled
force costs the unscaled chord divided by $g_0$ per face.
Crossing the two once-hit matrices needs two propagators and costs
$C g_0^2/m^2$ by the trace inequality. The twice-hit terms cost
$C(g_0/m)(1+g_0/m)$. Both vanish. The single coefficient gives
$\mathbb E_m[X(v,u)F]=-2K_m\int f^2+o(1)$ and the curvature
test gives $\mathbb E_m F^2=\kappa\int f^2+o(1)$.
Schwarz in the original vacuum yields the bound.

For a central direction no cubic terms occur. Take $f$ radial
in a smaller ball in the cell. The angular average of the
exact-form projector is half the identity by coordinate
symmetry and trace three. The one-hit reading against $F$
is therefore $-m\int f^2+o(m)$ and its variance test gives
$\mathbb E_m F^2=\tfrac12\int f^2+o(1)$. The same argument gives
the lower bound $(2+o(1))m^2\int f^2$ on the displayed double
diagnostic there. In both cases the unscaled coefficient is
singular at $m=\alpha^{-1/8}$. For zero Lie dimension all
these insertions vanish.

