# A nonlinear gauge block with the prescribed linear multiplier

The [free gauge-partner construction](blocked_gauge.md) supplies a real,
exponentially local continuum-to-link matrix $Q$ and scalar block $b_0$
with

$$
Q(p)\,\mathrm i p=q(p)b_0(p),\qquad
q_\mu(p)=e^{\mathrm i p_\mu}-1,\qquad b_0(0)=1.
$$

The scalar block is not a Lie-algebra homomorphism. This calculation gives an
explicit nonlinear link block with derivative exactly $Q$. Its gauge
parameter depends on the continuum connection. That dependence repairs the
non-Abelian bracket, including the opposite-reciprocal-mode counterexample in
[the obstruction diagnostics](blocked_gauge_obstructions.py).

**Scope.** The input is a smooth bounded anti-Hermitian $\mathfrak{su}(2)$
connection on $\mathbb R^4$, in a fixed trivialization, or a smooth periodic
connection in a fixed trivialization on a torus. The bounds below hold on
sets with bounded connection and first derivative. No statement about
arbitrary bundles, surjectivity of the block, a fine-gauge Schur inverse, the
mixed SUSY Ward equation, or quantum integration is made.

## 1. Gauge and link conventions

Write the continuum connection as $a=a_\nu\,\mathrm dx^\nu$. The finite
gauge transformation and the BRST differential use the repository's signs:

$$
a^g=g^{-1}ag+g^{-1}\mathrm dg,\qquad
sa=\mathrm dc+[a,c],\qquad sc=-c^2.
$$

Here $c$ is the odd continuum gauge ghost, matrix multiplication includes
its Grassmann coefficients, and $c^2=\tfrac12[c,c]$ uses the graded bracket.
The symbol $s$ is an odd derivation. The coordinate derivative $\mathrm d$
does not change Grassmann parity.

For $y=x+e_\mu$, let $W_{xy}[a]$ be the ordinary oriented edge holonomy
with

$$
W_{xy}[a^g]=g_x^{-1}W_{xy}[a]g_y,\qquad
sW_{xy}=W_{xy}c_y-c_xW_{xy}.
$$

Along a path $z(u)$ starting at $x$, its convention is
$\partial_u W(x,z(u))=W(x,z(u))\dot z^\nu a_\nu(z(u))$, with initial
value one. Thus its linearization, denoted by the row $P_\mu$, is

$$
(P_\mu a)(x)=\int_0^1 a_\mu(x+u e_\mu)\,\mathrm du,
\qquad
P_{\mu\nu}(p)=\delta_{\mu\nu}
\frac{e^{\mathrm i p_\mu}-1}{\mathrm i p_\mu},
\qquad P(p)\,\mathrm i p=q(p).
$$

The quotient is filled in by its entire value at $p_\mu=0$. This $P$
is only the edge-integration matrix in this note; it is not the fermionic
projection denoted by $P$ in the blocked-gluino calculation.

Every continuum kernel in this note acts with displacement $+z$: for
example,

$$
(b_0c)(x)=\int_{\mathbb R^4}b_0(z)c(x+z)\,\mathrm d^4z,
\qquad
b_0(p)=\int_{\mathbb R^4}b_0(z)e^{\mathrm i p\cdot z}\,\mathrm d^4z.
$$

Consequently $\int b_0(z)\,\mathrm d^4z=1$. Sampling the result at sites
is implicit when it is a lattice variable.

## 2. Decompose the prescribed block without a massless inverse

Define the row $T$, from continuum one-forms to site matrices, by straight
radial integration:

$$
(Ta)(x)=\int_{\mathbb R^4}b_0(z)
\int_0^1z^\nu a_\nu(x+u z)\,\mathrm du\,\mathrm d^4z.
$$

For every smooth scalar matrix $f$ with polynomially bounded first
derivatives, the fundamental theorem of calculus gives

$$
\begin{aligned}
(T\,\mathrm df)(x)
&=\int b_0(z)\int_0^1
\frac{\mathrm d}{\mathrm du}f(x+u z)\,\mathrm du\,\mathrm d^4z\\
&=\int b_0(z)[f(x+z)-f(x)]\,\mathrm d^4z\\
&=(b_0f)(x)-f(x).
\end{aligned}
$$

Equivalently,

$$
T_\nu(p)=\frac1{\mathrm i}\int_0^1
\left.\partial_{k_\nu}b_0(k)\right|_{k=up}\,\mathrm du,
\qquad T(p)\,\mathrm i p=b_0(p)-1.
$$

Set

$$
M_{\mu\nu}(p)=Q_{\mu\nu}(p)-P_{\mu\nu}(p)
-q_\mu(p)T_\nu(p).
$$

This is an exact decomposition, and

$$
M(p)\,\mathrm i p
=q b_0-q-q(b_0-1)=0.
$$

In position space this last equality is the distributional identity
$M\,\mathrm df=0$. It also applies to scalar functions growing at most
polynomially, because the kernels below have exponential moments.

## 3. Covariantize the transverse part by radial curvature

Let

$$
F_{\rho\nu}[a]=\partial_\rho a_\nu-\partial_\nu a_\rho+[a_\rho,a_\nu].
$$

For a fixed base site $x$, use straight radial holonomies to define

$$
a^{\mathrm{rad}}_{x,\nu}(z)=
\int_0^1 u z^\rho
W(x,x+u z)F_{\rho\nu}(x+u z)W(x,x+u z)^{-1}\,\mathrm du.
$$

Every matrix here is in the fiber at $x$. The holonomy endpoint law gives
the exact transformation

$$
a^{\mathrm{rad}}_{x,\nu}[a^g](z)
=g_x^{-1}a^{\mathrm{rad}}_{x,\nu}[a](z)g_x.
$$

This is the usual radial-gauge connection: if
$\Omega_x(z)=\int_0^1z^\rho a_\rho(x+u z)\,\mathrm du$, its degree-one
part in the input connection is

$$
a^{\mathrm{rad},(1)}_{x,\nu}(z)
=a_\nu(x+z)-\partial_{z^\nu}\Omega_x(z).
$$

For clarity, the identity follows directly from

$$
\begin{aligned}
\partial_{z^\nu}\Omega_x(z)
&=\int_0^1[a_\nu(x+u z)+u z^\rho\partial_\nu a_\rho(x+u z)]\,\mathrm du,\\
a_\nu(x+z)
&=\int_0^1\frac{\mathrm d}{\mathrm du}
[u a_\nu(x+u z)]\,\mathrm du\\
&=\int_0^1[a_\nu(x+u z)+u z^\rho\partial_\rho a_\nu(x+u z)]\,\mathrm du.
\end{aligned}
$$

Define a site-adjoint matrix for each edge direction by

$$
E_\mu(x)[a]=\sum_\nu\int
M_{\mu\nu}(z)a^{\mathrm{rad}}_{x,\nu}(z)\,\mathrm d^4z.
$$

The notation includes integration against the finite edge measures contained
in $M$. It obeys

$$
E_\mu[a^g](x)=g_x^{-1}E_\mu[a](x)g_x,
\qquad E_\mu^{(1)}(x)=M_\mu a(x).
$$

The second equality uses $M\,\mathrm d\Omega_x=0$. No inverse Laplacian
or division by a characteristic polynomial has been introduced.
To justify the distributional identity for this noncompact function, bounded
$a,\partial a$ give
$\|\Omega_x(z)\|+\|\partial_z\Omega_x(z)\|\le C(1+|z|)$.
Apply $M\,\mathrm d=0$ first to a smooth compactly supported cutoff of
$\Omega_x$, then send the cutoff radius to infinity. The boundary terms
vanish by the exponential moment of $M$.

## 4. Exact nonlinear link map and its cocycle

Set $X_x[a]=(Ta)(x)$ and $h_x[a]=e^{X_x[a]}$. For $y=x+e_\mu$, define

$$
\boxed{
\mathcal U_{xy}[a]
=h_x[a]^{-1}e^{E_\mu(x)[a]}W_{xy}[a]h_y[a].
}
$$

The continuum fields are anti-Hermitian, and the scalar kernels are real.
Thus $X,E$ are anti-Hermitian and traceless, and $\mathcal U_{xy}\in SU(2)$.
Its degree-one coefficient is exactly the prescribed block:

$$
\begin{aligned}
\mathcal U_{xy}^{(1)}
&=-X_x+E_\mu^{(1)}+P_\mu a+X_y\\
&=q_\mu Ta+M_\mu a+P_\mu a=Q_\mu a.
\end{aligned}
$$

Define the induced coarse gauge transformation

$$
\mathcal G_x(a,g)=h_x[a]^{-1}g_x h_x[a^g].
$$

The exact endpoint transformation is

$$
\mathcal U_{xy}[a^g]
=\mathcal G_x(a,g)^{-1}\mathcal U_{xy}[a]\mathcal G_y(a,g).
$$

Since $(a^g)^f=a^{gf}$, the field dependence obeys the exact cocycle law

$$
\begin{aligned}
\mathcal G_x(a,g)\mathcal G_x(a^g,f)
&=h_x[a]^{-1}g_x h_x[a^g]
h_x[a^g]^{-1}f_x h_x[a^{gf}]\\
&=h_x[a]^{-1}(gf)_x h_x[a^{gf}]
=\mathcal G_x(a,gf).
\end{aligned}
$$

It is this cocycle, rather than a homomorphism $g\mapsto b_0g$, that
implements non-Abelian gauge transformations.

## 5. The field-dependent ghost and the bracket repair

The induced odd coarse ghost is

$$
\boxed{c'_x=h_x^{-1}c_xh_x+h_x^{-1}sh_x.}
$$

Directly differentiating the link map gives the repository's BRST law

$$
s\mathcal U_{xy}=\mathcal U_{xy}c'_y-c'_x\mathcal U_{xy}.
$$

To check its square with all odd signs, temporarily set
$\eta=h^{-1}ch$, $\theta=h^{-1}sh$. Then

$$
s(h^{-1})=-h^{-1}(sh)h^{-1},
$$

$$
\begin{aligned}
s\eta
&=-\theta\eta+h^{-1}(sc)h-h^{-1}c(sh)\\
&=-\theta\eta-\eta^2-\eta\theta,\\
s\theta
&=-\theta^2+h^{-1}s^2h=-\theta^2,\\
sc'&=-(\eta+\theta)^2=-(c')^2.
\end{aligned}
$$

Here $s^2h=0$ follows from the continuum BRST differential acting on
the explicit functional $h[a]$.

The degree-zero and degree-one terms of the ghost in powers of the even
connection are explicit. With $b=(b_0c)(x)$,

$$
c'^{(0)}_x=b,
\qquad
c'^{(1)}_x=T[a,c](x)+\frac12[c_x+b,X_x].
$$

Indeed $sX=T\,\mathrm dc+T[a,c]=b-c_x+T[a,c]$, while the required
homogeneous terms of the two dressed expressions are

$$
(h^{-1}ch)^{(0)}=c_x,\qquad
(h^{-1}ch)^{(1)}=[c_x,X_x],
$$

$$
(h^{-1}sh)^{(0)}=b-c_x,\qquad
(h^{-1}sh)^{(1)}=T[a,c]-\frac12[X_x,b-c_x].
$$

The ghost equation at $a=0$ displays precisely how the missing bracket
returns. The braces in the following calculation are the ordinary matrix
anticommutator of two odd matrices, including their Grassmann coefficients:

$$
\left.s\,T[a,c]\right|_{a=0}
=T\big[(\mathrm dc)c+c(\mathrm dc)\big]
=T\,\mathrm d(c^2)=b_0(c^2)-c_x^2,
$$

$$
\left.s\,\frac12[c_x+b,X_x]\right|_{a=0}
=-\frac12\{c_x+b,b-c_x\}=c_x^2-b^2.
$$

Therefore

$$
\left.sc'_x\right|_{a=0}
=-b_0(c^2)+[b_0(c^2)-c_x^2]+[c_x^2-b^2]
=-b^2.
$$

In particular, let $\zeta_1,\zeta_2$ be independent odd constants and
$[T_1,T_2]\ne0$. For

$$
c(x)=\zeta_1e^{2\pi\mathrm i x_1}T_1
+\zeta_2e^{-2\pi\mathrm i x_1}T_2,
$$

the existing gauge chain forces
$b_0(2\pi e_1)=b_0(-2\pi e_1)=0$, whereas $b_0(0)=1$. Thus

$$
b=0,\qquad
b_0(c^2)=c_x^2=\zeta_1\zeta_2[T_1,T_2].
$$

The three displayed contributions to $sc'|_{a=0}$ are respectively

$$
-\zeta_1\zeta_2[T_1,T_2],\qquad
0,\qquad +\zeta_1\zeta_2[T_1,T_2].
$$

They cancel exactly. The original failure of the scalar block to preserve
the bracket remains true; the quadratic field dependence supplies its missing
term.

For the coarse logarithmic link coordinate $A=\log\mathcal U$ near the
identity, $A^{(1)}=Qa$, and the same conventions give the homogeneous
coefficients

$$
(sA)^{(0)}=c'^{(0)}_y-c'^{(0)}_x,
$$

$$
(sA)^{(1)}=c'^{(1)}_y-c'^{(1)}_x
+\frac12[A^{(1)},c'^{(0)}_x+c'^{(0)}_y].
$$

The difference $c'^{(1)}_y-c'^{(1)}_x$ must not be dropped when inserting
the induced ghost.

## 6. Locality and the remaining boundary

The previously established bounds on $b_0(z)$ give

$$
\|Ta(x)\|
\le\|a\|_\infty\int |b_0(z)|\,|z|\,\mathrm d^4z.
$$

The same integral with an additional factor $e^{\delta|z|}$ is finite for
sufficiently small positive $\delta$. Thus $T$ is an exponentially
localized finite measure as an operator on bounded one-forms. The matrix
$M$ is a sum of the exponentially decaying $Q$ kernel, the finite edge
measure $P$, and two translated copies of $T$. It has an exponential
moment as well.

For real anti-Hermitian connections radial holonomies are unitary. Use the
Euclidean norm on direction indices and the color operator norm, and let
$\|F\|_\infty$ bound the contraction
$v\mapsto(\sum_\rho v^\rho F_{\rho\nu})_\nu$ for $|v|=1$. Then

$$
\|a^{\mathrm{rad}}_x(z)\|
\le\frac{|z|}{2}\,\|F\|_\infty
$$

A derivative of a holonomy inserts
a variation integrated along its path. At any fixed derivative order it
introduces only polynomial factors in the path length. Every field argument
on a radial path from $x$ to $x+z$ lies at distance at most $|z|$ from
$x$. Integrating those polynomial factors against the exponential moments
of $M$ proves locality of the Taylor kernels of $E,h,\mathcal U$
and the induced ghost in the distributional sense. These kernels include
edge measures and local derivatives of distributions; they are not all
ordinary functions. Explicitly, on a bounded $C^1$ set of backgrounds,
if one of the variations $b_j$ is supported at distance at least $R$
from $x$, then for each fixed order $m$

$$
\|D^mE[a](b_1,\ldots,b_m)(x)\|
\le C_{m,\eta}e^{-\eta R}\prod_j\|b_j\|_{C^1}.
$$

Indeed the path support forces $|z|\ge R$ in the relevant integrals, and

$$
\int_{|z|\ge R}(1+|z|)^{m+1}\,\mathrm d|M|(z)
\le e^{-\eta R}
\int e^{\eta|z|}(1+|z|)^{m+1}\,\mathrm d|M|(z)<\infty.
$$

Curvature contributes local first derivatives of the variations, which is
why the bound uses the $C^1$ norm. Products and derivatives of the matrix
exponential give the corresponding bounds for $h,\mathcal U,c'$; the
unit edge introduces only a fixed shift of the radius.
The constants at each fixed order are independent of the lattice volume.
For periodic connections all radial paths are evaluated on the periodic
cover, retaining their winding transports. Equivalently, an integral over
a fundamental cell contains the sum

$$
\sum_{n\in\mathbb Z^4}M_{\mu\nu}(z+nL)
a^{\mathrm{rad}}_{x,\nu}(z+nL),
$$

where $nL=(n_1L_1,\ldots,n_4L_4)$ and $L_\mu$ are the torus periods.
The radial factor must remain inside this sum: it need not be periodic in
its displacement. Periodizing only $M$ and attaching a single shortest
path would define a different operator on a background with holonomy.

This gives an explicit local nonlinear completion of the **linear gauge
block**, with a connection-dependent gauge action on the output links. It
does not furnish an inverse to that block. It also does not identify its
stationary-blocked fermion vertex with the fixed reconstructed-background
operator $D[U]$. Those comparisons and the mixed cubic SUSY equation are
separate requirements.

The [exact code certificate](nonlinear_gauge_block.py) checks the coefficient
of the induced ghost, its odd differential signs, the opposite-reciprocal-mode
repair, and the logarithmic-link BRST sign. It does not numerically evaluate
the infinite kernels or substitute a finite-dimensional example for the
locality argument.
