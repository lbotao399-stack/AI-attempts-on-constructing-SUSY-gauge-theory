# A nonlinear gauge action with the exact blocked Hessian

The [blocked gauge construction](blocked_gauge.md) fixes a positive, exponentially local Hessian $H_g$ compatible with the existing gluino kernel and link variation. Here that same Hessian is realized by a real, nonnegative, gauge-invariant action on admissible $SU(2)$ links. Its cubic vertex is explicit. This solves the nonlinear **gauge-action** completion; the mixed supersymmetry Ward equation is a separate requirement.

**Theorem.** Retain the hypotheses and the specific $H_g$ of the blocked gauge construction. On every finite periodic hypercubic lattice, impose the existing adjoint admissibility condition

$$
\|\mathbf1-\operatorname{Ad}U_{\mu\nu}(x)\|_{\rm op}<\varepsilon<\tfrac1{30}.
$$

The formulas below define a real gauge-invariant action $S_g[U]\ge0$, with a volume-uniform bound on its density and exponentially local derivatives of every fixed order. Its Hessian at $U=\mathbf1$ is exactly $H_g$, with the existing field normalization. An explicit further bound on $\varepsilon$ makes the action uniformly coercive in the adjoint plaquette logarithm, including on components with nontrivial holonomy. The cubic coefficient obeys the gauge BRST Ward equation in the repository's sign convention.

## 1. An exact positive plaquette factorization

Use the existing $q_\mu(k)=e^{\mathrm i k_\mu}-1$, the direction-space covariance $G(k)$, and $H_g(k)$ from the preceding construction. Indices $I=(\mu,\nu)$, $J=(\rho,\sigma)$ run over the six oriented pairs with $\mu<\nu$, $\rho<\sigma$. Define the six-by-four curl matrix $d_q(k)$ by

$$
[d_q(k)A]_{\mu\nu}=q_\mu(k)A_\nu-q_\nu(k)A_\mu.
$$

For a four-by-four matrix $M$, its exterior square in this ordered pair basis means

$$
[\mathop{\wedge}\nolimits^2 M]_{\mu\nu,\rho\sigma}
=M_{\mu\rho}M_{\nu\sigma}-M_{\mu\sigma}M_{\nu\rho}.
$$

At nonzero real momentum define the six-by-six matrix

$$
\mathcal K(k)=
\frac{\mathop{\wedge}\nolimits^2G(k)^{-1}}
{q(-k)^TG(k)^{-1}q(k)}.
$$

The exterior-square identity is valid for arbitrary matrix entries and independent opposite-momentum vectors. Its $(\mu,\nu)$ entry expands as

$$
\begin{aligned}
&[d_q(-k)^T(\mathop{\wedge}\nolimits^2G^{-1})d_q(k)]_{\mu\nu}\\
&=\sum_{r,s}q_r(-k)
\left[(G^{-1})_{rs}(G^{-1})_{\mu\nu}
-(G^{-1})_{r\nu}(G^{-1})_{\mu s}\right]q_s(k)\\
&=(q(-k)^TG^{-1}q(k))(G^{-1})_{\mu\nu}
-(G^{-1}q(k))_\mu(q(-k)^TG^{-1})_\nu.
\end{aligned}
$$

Dividing by the displayed scalar gives the exact factorization

$$
H_g(k)=d_q(-k)^T\mathcal K(k)d_q(k).
$$

For real $k\ne0$, $G^{-1}$ is positive definite and the scalar denominator is positive. The exterior square is positive definite because

$$
\mathop{\wedge}\nolimits^2G^{-1}
=(\mathop{\wedge}\nolimits^2G^{-1/2})^\dagger
(\mathop{\wedge}\nolimits^2G^{-1/2}).
$$

There is no singularity at zero. In the notation of §3 of the blocked gauge construction,

$$
G(p)^{-1}=p^2T(p)^{-1},\qquad
q(-p)^TG(p)^{-1}q(p)=p^4v(p),\qquad T(0)=\mathbf1,\quad v(0)=1.
$$

Each entry of the exterior square is quadratic in its matrix entries. Therefore

$$
\mathcal K(p)=\frac{\mathop{\wedge}\nolimits^2T(p)^{-1}}{v(p)},
\qquad \mathcal K(0)=\mathbf1_6.
$$

This proves holomorphy through the small complex null cone. Away from zero, the original expression is holomorphic near each real torus point. Thus $\mathcal K$ is periodic and holomorphic on a common nonzero strip. It is positive definite on the whole compact real torus, including zero; its smallest eigenvalue has a strictly positive minimum.

## 2. A local square root and its inverse

Define

$$
\mathcal S(k)=\mathcal K(k)^{1/2},\qquad
\mathcal T(k)=\mathcal K(k)^{-1/2},
$$

using the positive matrix square root at real momentum. These matrices also have a common holomorphic strip. To see this directly, enclose the compact positive spectral interval of $\mathcal K(k)$, for all real $k$, in one contour contained in the cut plane $\mathbb C\setminus(-\infty,0]$. The holomorphic functional calculus gives

$$
\mathcal S(k)=\frac1{2\pi\mathrm i}
\oint z^{1/2}(z\mathbf1-\mathcal K(k))^{-1}\,\mathrm dz,
\qquad
\mathcal T(k)=\frac1{2\pi\mathrm i}
\oint z^{-1/2}(z\mathbf1-\mathcal K(k))^{-1}\,\mathrm dz.
$$

The contour stays disjoint from the spectra on a sufficiently small common strip by compactness and continuity of the matrix resolvent. At real momentum the matrices are Hermitian, and their reality relations imply real Fourier kernels. Define these kernels with the convention

$$
\mathcal S(d)=\int_{[-\pi,\pi]^4}\frac{\mathrm d^4k}{(2\pi)^4}
e^{-\mathrm i k\cdot d}\mathcal S(k),\qquad
\mathcal T(d)=\int_{[-\pi,\pi]^4}\frac{\mathrm d^4k}{(2\pi)^4}
e^{-\mathrm i k\cdot d}\mathcal T(k),\qquad d\in\mathbb Z^4.
$$

For some $\eta_0>0$, every $0<\eta<\eta_0$ satisfies

$$
\sum_{d\in\mathbb Z^4}e^{\eta|d|_1}
\big(\|\mathcal S(d)\|+\|\mathcal T(d)\|\big)<\infty,
\qquad |d|_1=\sum_\mu|d_\mu|.
$$

All matrix norms here act on the six pair components. The identity $\mathcal S(k)\mathcal T(k)=\mathbf1$ gives the exact convolution relation

$$
\sum_{d+e=n}\mathcal S(d)\mathcal T(e)=\delta_{n0}\mathbf1_6.
$$

## 3. A globally defined adjoint plaquette logarithm

The positively oriented plaquette based at $x$ is

$$
U_{\mu\nu}(x)=U_\mu(x)U_\nu(x+\hat\mu)
U_\mu(x+\hat\nu)^{-1}U_\nu(x)^{-1}.
$$

Define the Lie-algebra-valued curvature

$$
X_{\mu\nu}(x)=\operatorname{ad}^{-1}
\log\big(\operatorname{Ad}U_{\mu\nu}(x)\big).
$$

Here $\operatorname{ad}$ is the usual linear isomorphism from $\mathfrak{su}(2)$ to its three-dimensional adjoint skew-matrix algebra, and $\operatorname{ad}^{-1}$ is its inverse on that algebra. The logarithm is defined by the convergent matrix series

$$
\log R=\sum_{n\ge1}\frac{(-1)^{n+1}}n(R-\mathbf1)^n,
\qquad \|R-\mathbf1\|<\varepsilon<1.
$$

For the real orthogonal matrix $R=\operatorname{Ad}U_{\mu\nu}$, this logarithm is real and skew: its transpose is $\log R^{-1}=-\log R$. Thus $X$ is a real $\mathfrak{su}(2)$ field on every admissible component. No logarithm of an individual link is needed. In particular, plaquettes near the fundamental center element $-\mathbf1$ cause no branch singularity.

Use the already fixed positive invariant color inner product, denoted $(\ ,\ )$, and its norm. The finite constant

$$
c_{\rm ad}=\sup_{Y\ne0}\frac{\|Y\|}{\|\operatorname{ad}Y\|_{\rm op}}
$$

depends only on that chosen metric, not on a new field normalization. The series implies the uniform bound

$$
\|X_{\mu\nu}(x)\|
\le c_{\rm ad}\sum_{n\ge1}\frac{\varepsilon^n}{n}
\le c_{\rm ad}\frac{\varepsilon}{1-\varepsilon}.
$$

## 4. Covariant transport and the nonlinear action

For each displacement $d\in\mathbb Z^4$, choose the coordinate-ordered path from $x$ to $x+d$: take $d_1$ signed steps in direction 1, then $d_2$ in direction 2, then directions 3 and 4. A negative step uses the inverse link at the preceding site. Let $P_x(d;U)$ be its ordered link product.

On a finite torus, retain **all** displacements $d\in\mathbb Z^4$, evaluate the links periodically, and keep their corresponding paths, including windings. Thus two displacements with the same endpoint can carry different transports. This is the periodization appropriate to arbitrary flat holonomies; replacing all winding transports by a single shortest path would change the nonlinear operator.

For any six-component adjoint site field $Y$, define

$$
(\mathcal S_UY)_I(x)
=\sum_{d\in\mathbb Z^4}\sum_J
\mathcal S_{IJ}(d)\operatorname{Ad}(P_x(d;U))Y_J(x+d).
$$

The definition of $\mathcal T_U$ is the same with $\mathcal T(d)$. Set

$$
Z_I(x)=(\mathcal S_UX)_I(x),\qquad
S_g[U]=\frac12\sum_{x,I}(Z_I(x),Z_I(x)).
$$

This is an absolutely convergent definition. The transport is orthogonal in the invariant color metric, and the coefficient kernels are absolutely summable. Each term in the action is a real square.

Use exactly the repository's gauge convention,

$$
U_\mu^g(x)=g(x)^{-1}U_\mu(x)g(x+\hat\mu).
$$

Then $X^g(x)=\operatorname{Ad}(g(x)^{-1})X(x)$, while

$$
P_x(d;U^g)=g(x)^{-1}P_x(d;U)g(x+d).
$$

Consequently $Z^g(x)=\operatorname{Ad}(g(x)^{-1})Z(x)$ and $S_g[U^g]=S_g[U]$ exactly. This proof uses neither a gauge choice nor a trivialization near a flat background.

For explicit bounds define

$$
M_{\mathcal S}=\sum_d\|\mathcal S(d)\|,\qquad
M_{\mathcal T}=\sum_d\|\mathcal T(d)\|.
$$

For fixed $d$, translation by $d$ followed by the point-dependent adjoint transport is unitary on the finite-torus $\ell^2$ space. The triangle inequality therefore gives

$$
\|\mathcal S_U\|_{\ell^2\to\ell^2}\le M_{\mathcal S},\qquad
\|\mathcal T_U\|_{\ell^2\to\ell^2}\le M_{\mathcal T}.
$$

Writing $|\Lambda|$ for the number of lattice sites, the complete action satisfies

$$
0\le S_g[U]\le\frac{M_{\mathcal S}^2}{2}\|X\|_{\ell^2}^2
\le3|\Lambda|c_{\rm ad}^2M_{\mathcal S}^2
\frac{\varepsilon^2}{(1-\varepsilon)^2}.
$$

## 5. Exponential locality on arbitrary admissible backgrounds

All fixed-order derivatives of the plaquette logarithm are uniformly bounded when $\|\mathbf1-\operatorname{Ad}U_{\mu\nu}\|\le\varepsilon<1$. This follows by termwise differentiation of its power series: the $m$-th derivative is bounded by a convergent sum of a polynomial of degree $m$ in $n$, times $\varepsilon^{n-m}$. Its dependence is restricted to the four plaquette links.

A path of displacement $d$ has $|d|_1$ links. Taking $m$ directional link derivatives of its adjoint transport gives a bound by a constant times $(1+|d|_1)^m$; repeated occurrences on a winding path are included in this factor. Its support and that of the endpoint plaquette lie within distance $|d|_1+2$ of the base $x$.

Let $r$ be the greatest distance from $x$ to the links at which a fixed set of derivatives is taken. The derivative of $Z(x)$ is bounded by a constant times

$$
\sum_{|d|_1\ge r-2}(1+|d|_1)^m\|\mathcal S(d)\|
\le e^{-\eta(r-2)}
\sum_d e^{\eta|d|_1}(1+|d|_1)^m\|\mathcal S(d)\|,
$$

for $0<\eta<\eta_0$, after choosing a slightly wider strip for the finite weighted sum. The Leibniz rule gives the same form of bound for the action density $\tfrac12\sum_I(Z_I(x),Z_I(x))$.

This also bounds derivatives of the full action coupling widely separated links. If their diameter is $D$, then $r\ge D/2$. For any one of those links $e_0$, also $r\ge\operatorname{dist}(x,e_0)$, so

$$
r\ge D/4+\operatorname{dist}(x,e_0)/2.
$$

Summing the density bound over $x$ leaves a constant times $e^{-\eta D/4}$, uniformly in the torus periods. This is exponential locality of every fixed-order interaction kernel, with explicit summable tails. The bounds do not require the links themselves to be near the identity.

## 6. A uniform coercivity bound

The action is nonnegative for the entire stated admissible domain. A further explicit small-curvature bound rules out cancellations in $\mathcal S_UX$.

For two displacements define the nonnegative integer

$$
N(d,e)=\sum_{\mu>\nu}|d_\mu e_\nu|.
$$

The concatenated coordinate paths for $d$ and $e$ can be changed into the coordinate path for $d+e$ using $N(d,e)$ exchanges of adjacent perpendicular signed steps, followed by cancellation of adjacent inverse steps. An exchange introduces one translated plaquette or its inverse, conjugated by a unitary transport. The adjoint norm of its deviation from identity is bounded by $\varepsilon$. Telescoping the products, whose other factors have norm one, yields

$$
\|\operatorname{Ad}(P_x(d)P_{x+d}(e))
-\operatorname{Ad}(P_x(d+e))\|_{\rm op}
\le\varepsilon N(d,e).
$$

The paths live on the universal cover even on a periodic lattice. Their difference is therefore a contractible plaquette word; no estimate on a noncontractible holonomy is being assumed.

The exact free convolution identity now gives

$$
\begin{aligned}
[(\mathcal S_U\mathcal T_U-\mathbf1)Y](x)
={}&\sum_{d,e}\mathcal S(d)\mathcal T(e)\\
&\times\big[\operatorname{Ad}(P_x(d)P_{x+d}(e))
-\operatorname{Ad}(P_x(d+e))\big]Y(x+d+e).
\end{aligned}
$$

Define the finite constants

$$
C_{\mathcal S\mathcal T}
=\sum_{d,e}\|\mathcal S(d)\|\|\mathcal T(e)\|N(d,e),\qquad
C_{\mathcal T\mathcal S}
=\sum_{d,e}\|\mathcal T(d)\|\|\mathcal S(e)\|N(d,e),
$$

$$
C_{\rm path}=\max(C_{\mathcal S\mathcal T},C_{\mathcal T\mathcal S}).
$$

Their convergence follows from the exponential moments in §2. The pointwise path estimate and the triangle inequality on $\ell^2$ give

$$
\|\mathcal S_U\mathcal T_U-\mathbf1\|\le\varepsilon C_{\mathcal S\mathcal T},
\qquad
\|\mathcal T_U\mathcal S_U-\mathbf1\|\le\varepsilon C_{\mathcal T\mathcal S}.
$$

If

$$
\varepsilon\le\frac1{2(1+C_{\rm path})},
$$

both products have norm-convergent inverse Neumann series. Thus $\mathcal S_U$ has both a left and a right inverse, which coincide, and

$$
\|\mathcal S_U^{-1}\|\le2M_{\mathcal T},\qquad
\frac{\|X\|_{\ell^2}^2}{8M_{\mathcal T}^2}
\le S_g[U]\le\frac{M_{\mathcal S}^2}{2}\|X\|_{\ell^2}^2.
$$

These are explicit constants determined by the free kernel, independent of lattice size and background component. On the adjoint-admissible domain the zero-action configurations then have central fundamental plaquettes, $U_{\mu\nu}\in\{\mathbf1,-\mathbf1\}$. Under the optional fundamental admissibility condition already described in the [gauge-measure construction](gauge_measure.md), only $U_{\mu\nu}=\mathbf1$ is allowed. The adjoint logarithm has not silently excluded the center sectors.

## 7. The Hessian and its normalization

Only for the Taylor expansion at the identity, write the links as $U_\mu(x)=e^{A_\mu(x)}$. At $A=0$,

$$
X=0,\qquad
\left.\frac{\mathrm d}{\mathrm ds}X_{\mu\nu}[e^{sA}](x)\right|_{s=0}
=A_\mu(x)+A_\nu(x+\hat\mu)-A_\mu(x+\hat\nu)-A_\nu(x)
=(d_qA)_{\mu\nu}(x).
$$

The derivative of the parallel transport multiplies $X[\mathbf1]=0$. Therefore

$$
\left.\frac{\mathrm d}{\mathrm ds}Z[e^{sA}]\right|_{s=0}
=\mathcal S*d_qA,
$$

$$
\left.\frac{\mathrm d^2}{\mathrm ds^2}S_g[e^{sA}]\right|_{s=0}
=\|\mathcal S*d_qA\|_{\ell^2}^2
=\sum_k A(-k)^TH_g(k)A(k).
$$

The invariant color pairing and the chosen Fourier-volume factor in the last sum are the same on both sides. At $U=\mathbf1$, the universal-cover sum periodizes the free convolution exactly. Thus the Hessian is the same $H_g$ at every allowed discrete momentum, including zero, with no multiplicative adjustment. Equivalently the quadratic action is $S_2=\tfrac12 A^TH_gA$.

## 8. Explicit cubic gauge vertex

For one plaquette, list its four oriented link fields in order:

$$
a_1=A_\mu(x),\quad a_2=A_\nu(x+\hat\mu),\quad
a_3=-A_\mu(x+\hat\nu),\quad a_4=-A_\nu(x).
$$

Let $P_1(A)$ and $P_2(A,A)$ denote the degree-one and degree-two coefficients of the plaquette logarithm. Multiplication of its four exponentials gives degree-two coefficient

$$
\frac12\sum_i a_i^2+\sum_{i<j}a_i a_j.
$$

Subtracting half the square of the degree-one coefficient, as prescribed by $\log(1+z)$, gives

$$
P_1(A)=\sum_i a_i=d_qA,\qquad
P_2(A,A)=\frac12\sum_{i<j}[a_i,a_j].
$$

These coefficients also apply to $X=\operatorname{ad}^{-1}\log\operatorname{Ad}U_{\mu\nu}$, because the adjoint representation intertwines exponentials and the local logarithm at the identity. Let $L_x(d;A)$ be the signed sum of the link fields along the chosen path. The first derivative of its adjoint transport acts on a color field as $[L_x(d;A),\,\cdot\,]$. The first two homogeneous coefficients of $Z$ are consequently

$$
(Z_1)_I(x)=\sum_{d,J}\mathcal S_{IJ}(d)(P_1)_J(A)(x+d),
$$

$$
(Z_2)_I(x)=\sum_{d,J}\mathcal S_{IJ}(d)
\left[(P_2)_J(A,A)(x+d)
+[L_x(d;A),(P_1)_J(A)(x+d)]\right].
$$

The exact degree-two and degree-three coefficients of the nonlinear action are

$$
S_2[A]=\frac12\sum_{x,I}((Z_1)_I,(Z_1)_I),\qquad
S_3[A]=\sum_{x,I}((Z_1)_I,(Z_2)_I).
$$

All these sums have exponential moments. The path transport term in $Z_2$ is required for the cubic gauge Ward identity.

## 9. Cubic gauge BRST identity in the fixed convention

The [gauge-measure construction](gauge_measure.md) uses

$$
sU_{xy}=U_{xy}c_y-c_xU_{xy},\qquad sc=-c^2.
$$

Here $c_x$ is the odd site ghost. In log-link coordinates the right-trivialized derivative of the exponential gives

$$
\frac{e^{\operatorname{ad}A}-1}{\operatorname{ad}A}sA
=e^{\operatorname{ad}A}c_y-c_x.
$$

The degree-zero and degree-one terms in $A$ are

$$
s_0A_{xy}=c_y-c_x,\qquad
s_1A_{xy}=\frac12[A_{xy},c_x+c_y].
$$

Label the plaquette corner ghosts by $c_0,c_1,c_2,c_3,c_4=c_0$, so the oriented $a_i$ goes from corner $i-1$ to corner $i$. Then

$$
s_0a_i=c_i-c_{i-1},\qquad
s_1a_i=\frac12[a_i,c_{i-1}+c_i],\qquad s_0P_1=0.
$$

The coefficient involving a fixed $a_i$ in $s_0P_2+P_1(s_1A)$ is

$$
\begin{aligned}
\frac12\bigg[
\sum_{j<i}(c_j-c_{j-1}),a_i\bigg]
&+\frac12\bigg[a_i,\sum_{j>i}(c_j-c_{j-1})\bigg]
+\frac12[a_i,c_{i-1}+c_i]\\
&=\frac12[c_{i-1}-c_0,a_i]
+\frac12[a_i,c_0-c_i]
+\frac12[a_i,c_{i-1}+c_i]\\
&=[a_i,c_0].
\end{aligned}
$$

Summing over the four oriented links proves

$$
s_0P_2+P_1(s_1A)=-[c_0,P_1].
$$

On any transport path the site differences telescope:

$$
s_0L_x(d;A)=c_{x+d}-c_x.
$$

Apply these two identities to the cubic coefficient:

$$
\begin{aligned}
(s_0Z_2+Z_1(s_1A))_I(x)
&=\sum_{d,J}\mathcal S_{IJ}(d)
\left[-[c_{x+d},(P_1)_J(x+d)]
+[c_{x+d}-c_x,(P_1)_J(x+d)]\right]\\
&=-[c_x,(Z_1)_I(x)].
\end{aligned}
$$

Since $s_0Z_1=0$, invariance of the fixed color metric gives

$$
s_0S_3+s_1S_2
=-\sum_{x,I}((Z_1)_I,[c_x,(Z_1)_I])=0.
$$

The same result follows from exact nonlinear covariance $sZ=-[c,Z]$, but the displayed expansion fixes the path, BCH, and ghost signs in the cubic vertex separately.

## 10. Exact bounds for a finite path radius

The [rational tail algorithm](nonlinear_gauge_tail.py) makes the infinite
definition computable to a specified certified error once a kernel envelope
has been supplied. It does not infer numerical envelope constants from an
unspecified reconstruction. Suppose that the certified input is

$$
\|\mathcal S(d)\|\le C u^{|d|_1},\qquad C\ge0,\quad 0<u<1,
$$

with rational $C,u$. Such envelopes follow from a bounded holomorphic
strip; their numerical constants must be established for the reconstruction
one actually implements. In four dimensions, the number of displacements
at positive radius $n$ is

$$
\sum_{j=1}^{\min(4,n)}2^j\binom4j\binom{n-1}{j-1}
=\frac83(n^3+2n),\qquad
\sum_{d\in\mathbb Z^4}u^{|d|_1}=\left(\frac{1+u}{1-u}\right)^4.
$$

For an integer $R\ge0$, write $a=R+1$. The envelope mass outside
radius $R$ is exactly

$$
\begin{aligned}
\tau_R
&=\frac{8C}{3}\sum_{n=R+1}^\infty(n^3+2n)u^n\\
&=\frac{8C}{3}u^a\left[
\frac{a^3+2a}{1-u}
+\frac{(3a^2+2)u}{(1-u)^2}
+\frac{3a u(1+u)}{(1-u)^3}
+\frac{u(1+4u+u^2)}{(1-u)^4}\right].
\end{aligned}
$$

The four terms follow by expanding
$(a+m)^3+2(a+m)=m^3+3am^2+(3a^2+2)m+a^3+2a$
and summing $u^m,m u^m,m^2u^m,m^3u^m$ by successive applications
of $u\partial_u$ to $(1-u)^{-1}$. No image tail has been omitted.

Restricting the definition of $Z$ to $|d|_1\le R$ gives an action
$S_g^{[R]}$ that is still exactly gauge invariant and nonnegative on
every background under consideration. Orthogonal transport gives the bounds

$$
\begin{aligned}
\|\mathcal S_U-\mathcal S_U^{[R]}\|&\le\tau_R,\\
\|\mathcal S_U^{[R]}\|&\le
C\left(\frac{1+u}{1-u}\right)^4-\tau_R,\\
|S_g[U]-S_g^{[R]}[U]|&\le
\frac{\|X\|_{\ell^2}^2}{2}\tau_R
\left[2C\left(\frac{1+u}{1-u}\right)^4-\tau_R\right].
\end{aligned}
$$

This follows by expanding the square of
$\mathcal S_U^{[R]}X+(\mathcal S_U-\mathcal S_U^{[R]})X$
and bounding its cross term and final square separately. The finite-radius
Hessian need not equal $H_g$. Since
$\|d_q(k)\|^2=\sum_\mu|q_\mu(k)|^2\le16$ at real momentum, its
uniform error is bounded by

$$
\|H_g^{[R]}-H_g\|
\le16\tau_R\left[2C\left(\frac{1+u}{1-u}\right)^4-\tau_R\right].
$$

Thus a finite path radius is never substituted into an exact infinite-kernel
Ward identity without its stated error bound. The code finds the smallest
integer radius satisfying the displayed action bound using only rational
comparisons. This is the smallest radius for that certificate, not a claim
that the bound is attained by the actual kernel.

The same envelope also provides the exact first-moment bound

$$
\sum_d|d|_1\|\mathcal S(d)\|
\le\frac{8C u(1+u)^3}{(1-u)^5}.
$$

Given envelopes for both $\mathcal S$ and $\mathcal T$, the product
of their first-moment bounds bounds both path constants in §6 because
$N(d,e)\le|d|_1|e|_1$. The algorithm returns a rational sufficient
admissibility threshold and the corresponding curvature lower and upper
coefficients, all independent of the volume and its holonomies.

## 11. Verification and scope

Run the independent exact algebra checks with

~~~sh
python3 -I -B n1/nonlinear_gauge_action.py
python3 -I -B n1/nonlinear_gauge_tail.py
~~~

The calculation verifies the exterior-square factorization with all sixteen entries of the inverse covariance and both momentum vectors independent. A dense positive example checks the six oriented plaquette components. A rational free-associative-algebra calculation derives the plaquette BCH term independently from the product of exponentials and verifies the full transported cubic BRST identity without using special $SU(2)$ trace relations. It detects an omitted transport term, a reversed BCH sign, and a reversed $s_1$ sign. A separate word calculation checks the plaquette-area count for all 6,561 pairs of signed unit-cube displacements. The tail program verifies the infinite generating-function identity, the radius endpoints, and the minimal certified cutoff using exact rational arithmetic. The estimates and analytic square-root construction above prove locality for the full infinite kernels; finite algebra checks are not substituted for those arguments.

The nonlinear action leaves the already constructed free supersymmetry identity intact because its Hessian is unchanged. It supplies an explicit cubic gauge vertex for the next mixed two-gluon/one-gluino calculation. It does **not** establish that mixed supersymmetry identity, interacting supercharge closure, or the supersymmetry quantum master equation. No such claim follows from gauge invariance alone.
