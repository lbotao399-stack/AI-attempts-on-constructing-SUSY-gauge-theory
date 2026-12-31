# The gluino contribution to the gauge kinetic term

[November §121, pp. 985–989](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=985) · [Two grids](regulator.md) · [Momentum sum](mesh.md) · [The gauge determinant](gauge-endpoint.md) · [Running projection](running-band.md)

Take the massless adjoint overlap on the actual gauge lattice of side
$2N$. Write $q=\pi/N$ for its first frequency. On the links in direction
$1$ put $\exp(t X\cos(q x_0+\theta))$, with $X=\mathrm i\sigma_3$.
Every other link is one. Use the two phases $\theta=0,-\pi/2$.

Let $J_N$ be the sum of the two second derivatives at $t=0$ of minus
the logarithm of the oriented gluino vacuum coefficient, divided by
$(2N)^4q^2$. The [mesh calculation](mesh.md) proves that there are
real constants $C_0,C_1$ independent of $N$ such that for $N\ge 2$,

$$
\left|J_N-\frac{2}{3\pi^2}\log N-C_0\right|
\le C_1\,\frac{1+\log N}{N}.
$$

This is the response at the **bare** scale. At a running scale
November also varies the graph of the occupied space and a local
scalar. The [comparison between scales](mesh.md#what-is-needed-for-the-sum-over-scales)
states the additional hypotheses for (121.3).

## Why the factor one half occurs only once

Let $P$ be the positive projection of the Hermitian Wilson kernel and
$P_+=(1+\gamma_5)/2$. At zero index their ranks agree. In orthonormal
frames of the two ranges the determinant of the compression of
$P_+P$ is the overlap of the filled wedges. Its squared modulus is

$$
\det H,\qquad H=AA^\dagger+1-P_+,\qquad A=P_+P.
$$

In (121.1) the graph changes $A$ to $P_+(1+C)P$, where
$C=(1-P)G_sP$ is the displacement at scale $s$. The bare value of
$C$ is zero. For the bare matrix write the overlap operator as

$$
D=P_+P+(1-P_+)(1-P).
$$

To see the determinant identity directly, express the identity map in
the output splitting by $P_+$ and the input splitting by $P$. Its
matrix $U$ is unitary. Write $U_{11},U_{22}$ for the square diagonal
blocks. In these same bases the matrix of $D$ is block diagonal with
precisely those blocks, hence

$$
\det D=\frac{\det U_{11}\det U_{22}}{\det U}
       =\det U_{11}\det(U^{-1})_{11}
       =|\det U_{11}|^2=\det H .
$$

For the middle equality eliminate the lower right block when it is
invertible and extend the complementary-minor identity by continuity
in invertible matrices. [GramZero](../formal/overlay/Paper/GramZero.lean)
and [GramDet](../formal/overlay/Paper/GramDet.lean) prove it through
zeros without choosing bases. [GramOverlap](../formal/overlay/Paper/GramOverlap.lean)
applies it to the signed adjoint hops.

The oriented [Pfaffian](sources.md) is nonnegative and its square is
$\det D$. At the trivial field it is strictly positive because every
momentum has antiperiodic boundary conditions. By continuity the
logarithm exists and the index stays zero in a neighborhood at each
fixed $N$. The action used in $J_N$ is exactly $-\tfrac12\log\det H$.
A further Majorana factor of $1/2$ would count the same square twice.

## A wave on two lattices

At matter site $x$ the initial point of a hop is $2x+\mathbf1$.
The transverse wave gives the same angle on both gauge links of that
hop. In matter units the phase is $2q x_0+q+\theta$ and the amplitude
is $2t$. With the two phases included the shift by $q$ is an
orthogonal change of the two real test functions. The normalization is
exact even before taking the second derivative,

$$
(2N)^4q^2t^2=N^4(2q)^2(2t)^2 .
$$

Compare [TwoGridWave](../formal/overlay/Paper/TwoGridWave.lean).
A derivative for unit amplitude on **one** matter link has a different
coefficient from a derivative for unit amplitude on every fine link.

Replace $x_0$ by $x_1$ for the longitudinal test. With $e_1$ the unit
step along the polarization, the periodic gauge parameter

$$
f(x)=-\frac{t\sin(q x_1+\theta-q/2)}{2\sin(q/2)}
\quad\text{satisfies}\quad
f(x)-f(x+e_1)=t\cos(q x_1+\theta).
$$

Thus $\exp(Xf(x))$ generates the longitudinal field exactly, including
the seam. [Longitudinal](../formal/overlay/Paper/Longitudinal.lean)
shows that its gluino vacuum coefficient stays fixed. We can subtract
the full longitudinal Hessian. In particular the second term below
must be retained,

$$
\frac{d^2}{dt^2}\left(-\frac12\log\det H\right)
=\frac12\operatorname{Tr}(H^{-1}\dot H H^{-1}\dot H)
 -\frac12\operatorname{Tr}(H^{-1}\ddot H).
$$

## From the Wilson kernel to the first vertex

Use matter momentum $p$ in $[-\pi,\pi)^4$, $r=|p|$, and
$T=-\mathrm i\,\mathrm{ad}(X)$. Its eigenvalues are $0,2,-2$, so
$\operatorname{tr}T^2=8$. Denote $\mathrm iP_+\gamma_\mu$ by
$D_\mu$ as in §121. For the free Wilson scalar $k$ and energy $\omega$
in the [free band](running-band.md#the-real-bound),

$$
\begin{aligned}
 A_0(p)&=\frac{\omega(p)+k(p)}{2\omega(p)}P_+
 +\frac{1}{2\omega(p)}
   \sum_{\substack{\mu\\\text{axes}}}\sin p_\mu\,D_\mu ,\\
 H_0(p)|_+&=\frac{\omega(p)+k(p)}{2\omega(p)}\,1_+,\\
 D_\mu D_\nu^\dagger+D_\nu D_\mu^\dagger
 &=2\delta_{\mu\nu}P_+ .
\end{aligned}
$$

The identity on color is implicit. At $p=0$ the scalar vanishes.
Since $\omega^2-1$ has degree at least four at the origin, the first
derivative of $A_0$ in direction $\mu$ is $D_\mu/2$ and the quadratic
part of $H_0|_+$ is $r^2/4$.

For a complex fine wave $e^{\mathrm i h\cdot x}$ acting on links in
direction 1, let $V(h,p)$ be the first variation of $A$ from $p$ to
$p+2h$. Complex variations mean complex-linear extension from real
link angles. A constant link changes $p_1$ by $2tT$ in a basis
diagonalizing $T$. Hence

$$
 V(0,p)=2\partial_{p_1} A_0(p)\otimes T,\qquad
 V(0,0)=D_1\otimes T.
$$

Although $0$ is absent from the antiperiodic mesh, these identities
hold for the periodic momentum functions before sampling. To obtain
those functions use the [convergent Wilson series](locality.md).
At identity links each polynomial and each derivative is a sum over
walks. A factor $e^{\mathrm i h\cdot x}$ at a varied link carries
twice the matter frequency in its site variable. Each walk can be
lifted to the integer lattice. Winding signs are exactly the phases
of the incoming antiperiodic momentum, and the external wave is
periodic. This gives the same function at every mesh.

For a direct smoothness check, put $Y=1-H_W^2/256$. At the trivial
field $\|Y(p)\|\le255/256$ for every real momentum. With one or two
wave insertions in $Y^j$, unvaried factors are evaluated at the
successive shifted momenta. At most two factors are varied. Each
additional momentum derivative hits a bounded trigonometric polynomial.
With $d$ such derivatives the norm is at most
$C_d(1+j)^{d+2}(255/256)^{\max(0,j-d-2)}$, including the prefactor
$H_W$. The binomial coefficients of $(1-Y)^{-1/2}$ are at most one.
All the required derivatives therefore converge uniformly.

## The two traces

Let $h=z e_\mu$ with $\mu=0$ or $1$. Write $R_\mu(p,z)$ for the first
variation of $H$ from $p$ to $p+2h$. Its exact formula and its
homogeneous term of degree one are

$$
\begin{aligned}
 R_\mu(p,z)&=V(h,p)A_0(p)^\dagger+
 A_0(p+2h)V(-h,p+2h)^\dagger,\\
 R_\mu^{(1)}(p,z)&=(p_1 P_++zD_\mu D_1^\dagger)\otimes T .
\end{aligned}
$$

Indeed the two terms containing $p$ add by the Clifford identity.
For $B=D_\mu D_1^\dagger$ one has $BB^\dagger=P_+$,
$B+B^\dagger=2\delta_{\mu1}P_+$ and $\operatorname{tr}P_+=2$.
Consequently

$$
 \operatorname{tr} R_\mu^{(1)}R_\mu^{(1)\dagger}
 =2(p_1^2+z^2+2\delta_{\mu1}p_1 z)\operatorname{tr} T^2 .
$$

[WaveSpin](../formal/overlay/Paper/WaveSpin.lean) and
[WaveVertex](../formal/overlay/Paper/WaveVertex.lean) use the
actual matrices of Steps 1 and 2.

Write $G(p)=H_0(p)^{-1}|_+$ and let $W_\mu(p,z)$ be the mixed second
derivative of $H$ on the waves $h,-h$ at incoming momentum $p$.
It is even in $z$. Denote the two finite spin and color traces by

$$
\begin{aligned}
 B_\mu(p,z)&=\operatorname{tr}
 \left(G(p+2h)R_\mu(p,z)G(p)R_\mu(p,z)^\dagger\right),\\
 C_\mu(p,z)&=\operatorname{tr}\left(G(p)W_\mu(p,z)\right).
\end{aligned}
$$

Here $C_\mu$ is a contact trace. The product of the two real cosine
coefficients gives $1/4$ on opposite transfers and the sine coefficients
give $1/4$ more. Equal signs cancel. Including $1/2$ from the Hessian
and $N^4/(2N)^4=1/16$ gives $1/64$ per signed transfer. Thus, summing
over all $N^4$ antiperiodic momenta,

$$
\begin{aligned}
 J_N&=\frac1{N^4}\sum_{\substack{p\\\text{matter mesh}}}
           F(p,q),\\
 F(p,q)&=\frac1{64q^2}
 \left[
 \sum_{\substack{z\in\{q,-q\}\\\text{transfers}}}
 (B_0(p,z)-B_1(p,z))-2(C_0(p,q)-C_1(p,q))
 \right].
\end{aligned}
$$

The [next calculation](mesh.md) evaluates this sum including the
contact term and the innermost mesh points.

## Two finite checks of the sign

At $N=2$ each momentum component is $\pm\pi/2$. Pair the eight
momenta with $p_0=\pi/2$ with their shifts by $\pi e_0$. On each
pair the transverse wave on the retained links multiplies by the
exchange matrix. At zero field $H_W^2=13$. Writing $M=H_W^2$,
differentiation at this scalar matrix gives

$$
\begin{aligned}
 (M^{-1/2})'&=-\frac{M'}{26\sqrt{13}},\\
 (M^{-1/2})''&=\frac1{\sqrt{13}}
 \left(-\frac{M''}{26}+\frac{3(M')^2}{4\cdot13^2}\right).
\end{aligned}
$$

[Direct matrix multiplication](check_screening.py) gives the following
terms in the Hessian for one pair of momenta, one unit charge and one
unit alternating angle on the matter lattice.

| Expression | Value |
|---|---:|
| $\frac12\operatorname{Tr}(H^{-1}\dot H H^{-1}\dot H)$ | $(33-9\sqrt{13})/169$ |
| $-\frac12\operatorname{Tr}(H^{-1}\ddot H)$ | $(18-6\sqrt{13})/169$ |
| $-\frac12(\log\det D)''$ | $(51-15\sqrt{13})/169$ |

There are eight momentum pairs, the sum of squared charges is eight
and the sum of squared retained amplitudes is four. Hence

$$
 \pi^2 J_2=\frac{\pi^2\cdot8\cdot8\cdot4}{4^4(\pi/2)^2}
 \frac{51-15\sqrt{13}}{169}
 =\frac{204-60\sqrt{13}}{169}<0 .
$$

There is no positivity assertion for $J_N$ at every $N$.

At $N=3$ fix the three momentum components other than $p_1$ at
$\pi/3$. For one positive spin and one unit charge the diagonal
of $H_0$ in the cyclic order $p_1=\pi/3,\pi,-\pi/3$ is
$(a,b,a)$ with $a=3/4$ and $b=(1+5/\sqrt{34})/2$.
Let $S$ cycle these momenta. A longitudinal gauge wave acts by the
commutator with $\mathrm i S$ up to a phase of modulus one.
For the conjugate wave the generator is $\mathrm i S^\dagger$.
Writing $G=H_0^{-1}$, the two traces before multiplication by $1/2$ are

$$
\begin{aligned}
 \operatorname{tr}(G[\mathrm iS,H_0]G[\mathrm i S^\dagger,H_0])
 &=\frac{2(a-b)^2}{ab},\\
 -\operatorname{tr}(G[\mathrm iS,[\mathrm i S^\dagger,H_0]])
 &=-\frac{2(a-b)^2}{ab}.
\end{aligned}
$$

Omitting the contact vertex would give a strictly positive response
to this gauge transformation.
