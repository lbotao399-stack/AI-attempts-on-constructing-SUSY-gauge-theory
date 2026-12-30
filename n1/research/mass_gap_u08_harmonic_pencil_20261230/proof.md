# Nonconstant quaternionic harmonic pencils

We use the real Euclidean structure on $\mathbb H$, right column vectors
and entries acting by left multiplication. Write $s_1\le s_2$ for the two
singular values for the Euclidean norm on $\mathbb H^2$. Matrix norms
are induced by this norm. Derivatives are real Fréchet derivatives in
operator norm. All balls are Euclidean.

## 1. Statement

Let $0<\alpha\le1/16$ and $E:B_1\subset\mathbb H\to M_2(\mathbb H)$.
Write $Q(q)=q I_2+E(q)$ and

$$
 V(\eta)=|\{q\in B_1:s_1(Q(q))\le\eta\}|,\qquad \eta>0 .
$$

**Theorem.** Suppose $\|E\|_\infty\le\alpha$.

1. If $E\in C^2$ and
   $\max(\|DE\|_\infty,\alpha\|D^2 E\|_\infty)\le10^{-6}$, then
   $V(\eta)\le C\eta(\alpha+\eta)^3$.
2. There is an absolute $\delta_*>0$ such that if $E\in C^3$ and

$$
 \max\{\|DE\|_\infty,\alpha\|D^2 E\|_\infty,
                  \alpha^2\|D^3 E\|_\infty\}\le\delta_* ,
$$

then $V(\eta)\le C\eta^2(\alpha+\eta)^2$ and, for every $\tau>0$,

$$
 |\{q\in B_1:s_1(Q(q))s_2(Q(q))\le\tau\}|\le C\tau^2.
$$

The constants are uniform in $E,\alpha,\eta$. We give an existence
proof for $\delta_*$ by compactness. The exponents of $\eta$ at fixed
$\alpha$ are optimal under the respective hypotheses. In particular,
even small **unscaled** $C^2$ norm does not ensure the second conclusion.
See [the two examples](sharpness.md).

## 2. Normalised patches and a Schur complement

Write $s_i(q)=s_i(Q(q))$. Consider either of the two events
$T=\{s_1\le\eta\}$ or $T=\{s_1s_2\le\tau\}$ and let $u$ be $\eta$
or $\sqrt\tau$ respectively. Then $s_1\le u$ on $T$.
For a unit vector $v$, $|qv|=|q|$, so $T$ is contained in
$|q|\le\alpha+u$. This proves the bounds for $u\ge\alpha$ by volume.
Henceforth $u<\alpha$ and we may take $T$ nonempty and compact.

Choose $p\in T$ minimising $r=s_2(p)$. For the scaled derivative bound
$\delta\le10^{-6}$ in the relevant assertion we have

$$
 (1-\delta)|q-p|\le s_1(q)+r,\qquad
 s_2(q)\le r+(1+\delta)|q-p|. \tag{0}
$$

Indeed $Q(q)=(q-p)I_2+Q(p)+E(q)-E(p)$. Test on a unit minimiser
at $q$ for the first inequality and take the operator norm for the
second. If $r\le40u$, the event costs $O(u^4)$. Otherwise $T$ lies
in a ball of radius $2r$ and $r\le s_2(q)\le4r$ there on $T$.
We only need a **single scale** even for the product event.

Write $M(q)=\max_{ij}|Q_{ij}(q)|$, so $M\le s_2\le2M$ by
Cauchy–Schwarz. At points in $T$ we have $r/2\le M\le 4r$ and
$M\le |q|+\alpha\le3\alpha$. Denote the threshold on $s_1$ by
$\xi=\eta$ in the first case and $\xi=\tau/r$ in the product case.
Both are at most $u$. Take a maximal set of centres in $T$ separated
by $\kappa r/2$ with $\kappa=10^{-3}$. There are $O(1)$ centres by
disjoint-ball packing. At a centre $q_0$ set
$M_0=M(q_0)$ and use

$$
 q=q_0+M_0 x,\qquad M_0^{-1} Q(q)=
 \begin{pmatrix} A&B\\ C&D\end{pmatrix},\qquad
 \varepsilon=\xi/M_0<1/20 .
$$

The balls $|x|\le\kappa$ cover $T$ in their original coordinates.
We work through $|x|\le2\kappa$, which stays in $B_1$ since
$|q_0|\le2\alpha$ and $M_0\le3\alpha$. At zero the largest entry
norm is one. On the enlarged ball all entries have norm at most two,
the diagonal derivatives differ from the identity by at most $\delta$,
the off-diagonal derivatives have norm at most $\delta$, and all
second derivatives have norm at most $3\delta$. In part 2 third
derivatives have norm at most $9\delta$.

For either pivot below, permute rows and columns to write the block as
$\left(\begin{smallmatrix}u&v\\w&z\end{smallmatrix}\right)$ with
$|u|\ge1/10$. A unit vector $(s,t)$ attaining the least singular value
has residuals $r_1,r_2$ of norm at most $\varepsilon$ on the sublevel.
Then

$$
 1\le |s|+|t|\le10\varepsilon+21|t|,\quad
 (z-wu^{-1}v)t=r_2-wu^{-1}r_1 .
$$

Consequently $|t|\ge1/42$ and $|z-wu^{-1}v|\le882\varepsilon$.
This is [`schur_bound`](HarmonicPencil.lean).

If $|B(0)|,|C(0)|<1/8$, simultaneous interchange of the two indices
ensures $|A(0)|=1$. Then $|A|\ge0.99$, $|B|,|C|\le0.13$.
The derivative of $D-CA^{-1}B$ differs from the identity by at most

$$
 \delta+2(0.13)\delta/0.99+(0.13)^2(1+\delta)/0.99^2<1/20.
$$

The Schur sublevel has diameter $O(\varepsilon)$ by integration on
segments, hence volume $O(\varepsilon^4)$.

In the remaining case interchange the two indices together if necessary
so that $b=B(0)$ satisfies $1/8\le|b|\le1$. Then $|B|\ge1/10$.
Interchanging just the columns for elimination gives

$$
 |F(x)|\le882\varepsilon,\qquad F=DB^{-1}A-C. \tag{1}
$$

The order of these factors matters.

## 3. The two-derivative bound

Put $I=B^{-1}$. On the enlarged ball

$$
 |I|\le10,\quad |I-b^{-1}|\le160\kappa\delta,\quad
 \|\partial I\|\le100\delta,\quad
 \|\partial^2 I\|\le300\delta+2000\delta^2.
$$

These follow from $I-b^{-1}=I(b-B)b^{-1}$ and
$\partial I=-I(\partial B)I$. Along a unit direction $h$ the second
derivative of $F$ is

$$
 D''IA+DI''A+DIA''+2D'I'A+2D'IA'+2DI'A'-C''.
$$

Replacing $2D'IA'$ by $2hb^{-1}h$ costs at most
$20(2\delta+\delta^2)+320\kappa\delta$. The other terms in total cost
at most $120\delta+4(300\delta+2000\delta^2)+800(1+\delta)\delta+3\delta$.
Thus the full error is at most $3000\delta$.

For $h\perp b$ the quaternion $hb^{-1}$ is pure imaginary, so
$hb^{-1}h=-(|h|^2/|b|^2)b$ by squaring and multiplying on the right
by $b$. Thus $\phi=-\langle F,b/|b|\rangle$ has Hessian at least
the identity on the three-plane $b^\perp$.

We will use the following elementary disk estimate twice. On a closed
two-disk where a real function has Hessian at least $\lambda I>0$,
the area on which its absolute value is at most $a$ is at most
$4\pi a/\lambda$. Take polar coordinates at a constrained minimiser
of the function **on the disk**. Along each ray inside it the initial
one-sided derivative is nonnegative, also for a boundary minimiser.
The radial derivative at distance $s$ is at least $\lambda s$.
The radial sublevel is an interval and its integral of $s\,ds$ is at
most $2a/\lambda$. Integrate in angle.

Slice the $x$ ball by any fixed two-plane parallel to a subspace of
$b^\perp$. The disk estimate and Fubini give $O(\varepsilon)$ in (1).
This proves the patch bound for part 1.

## 4. A perturbation of quaternionic squaring

Here is the local estimate needed for part 2. Let $K$ and $0<R<R'$
be fixed. For $f:B_{R'}\to\mathbb H$ of class $C^3$ assume

$$
 \|Df\|_\infty\le K,\qquad
 \|D^2(f-S)\|_\infty+\|D^3 f\|_\infty\le\sigma,
 \qquad S(y)=y^2.
$$

For sufficiently small $\sigma>0$ depending only on these fixed data,

$$
 |\{y\in\overline B_R: |f(y)|\le e\}|\le C e^2 . \tag{2}
$$

### 4.1. Blow-up at the smallest first derivative

Take $0<e<1$ and a point $p$ of the nonempty compact sublevel
minimising $m=\|Df(p)\|$. For any other point $p+h$ of this set,

$$
 (1-\sigma/2)|h|^2\le2e+m|h|,
$$

because $|h^2|=|h|^2$. For $\sigma\le1/2$ this gives
$|h|\le4\max(m,\sqrt e)$. For $m\le\sqrt e$ the volume is $O(e^2)$.
Otherwise set $H(u)=f(p+mu)/m^2$ and $a=e/m^2<1$. The rescaled set
lies in $\overline B_4$ and satisfies $|H|\le a$ and $1\le\|DH\|\le C$.
The upper bound follows from $\|DH(0)\|=1$ and the Hessian bound.
We have

$$
 \|D^2H-D^2S\|\le\sigma,\quad
 D^2S[h,k]=hk+kh,\qquad \|D^3H\|\le K\sigma .
$$

The available margin is at least $(R'-R)/\max(1,K)$. We prove a
local $O(a^2)$ estimate on fixed-radius balls about the rescaled set.

### 4.2. Rank at least two

Consider a reference derivative $T$ with $1\le\|T\|\le C$.
If $\mathrm{rank}\, T\ge2$, choose two input and two output coordinates
with invertible minor. Keeping the other two inputs fixed, the selected
output pair is co-Lipschitz on a small ball where its derivative minor
is within half the least singular value of that fixed minor.
Slice in these two inputs to obtain $O(a^2)$.

### 4.3. Rank one

Write $T=\mu e_0\langle w,\cdot\rangle$ for unit $e_0,w$ and $\mu\ge1$.
Use coordinates about the centre of the patch with $u=u_0+xw+v$,
$v\perp w$, and change $x$ to $s=\langle H(u),e_0\rangle$.
Since $\partial_x s$ is close to $\mu$, the inverse $x=X(s,v)$
exists on a product box with uniformly bounded Jacobian. In detail,
on a small cylinder $|x|,|v|\le r$ make
$\partial_x s\ge\mu/2$ and $\|\partial_v s\|\le\mu/8$. The image
contains $|s-s_0|\le\mu r/4$, $|v|\le r$, with $s_0$ the centre
value. A smaller ball about $u_0$ maps into the inner half of this box.
It suffices to estimate the residual

$$
 G_s(v)=\pi_{e_0^\perp} H(u_0+X(s,v)w+v)
$$

for $|s|\le a$. At the reference jet $(T,D^2S,0)$, with $h\in w^\perp$,

$$
 X_h=0,\quad X_{hh}=-2\langle h^2,e_0\rangle/\mu,\qquad
 (G_s)_{hh}=2\pi_{e_0^\perp}h^2,\quad
 (G_s)_{hhh}=3X_{hh}\pi_{e_0^\perp}(hw+wh).
 \tag{3}
$$

These identities follow by differentiating the fixed-$s$ constraint.
All derivatives through order three in (3) depend continuously on the
first three derivatives of $H$ wherever $\partial_x s\ge\mu/2$.
Consequently any fixed strict tolerance at the reference jet holds on
the whole product box for sufficiently small $\sigma$, chart radius,
and distance of the centre derivative to $T$.

* **$e_0$ nonreal.** The intersection of $w^\perp$ with the imaginary
  quaternions contains a two-plane. On it $h^2=-|h|^2$ and
  $\pi_{e_0^\perp}1\ne0$. A signed scalar component of $G_s$ has
  Hessian bounded below on that plane by (3). The disk estimate gives
  $O(a)$ in $v$ for each $s$.
* **$e_0$ real and $w$ nonreal.** The linear map
  $h\mapsto (k\mapsto\pi_{\mathrm{Im}}(hk+kh))$ on $w^\perp$
  is injective. Indeed take a nonzero pure imaginary $k\perp w$
  to force $\mathrm{Re}\,h=0$ and then $k\perp w$ with nonzero real
  part to force $\mathrm{Im}\,h=0$. Thus $v\mapsto DG_s(v)$ is
  co-Lipschitz by proximity of its derivative to a fixed injective
  linear map. The region $\|DG_s\|\le\sqrt a$ has diameter
  $O(\sqrt a)$ and volume $O(a^{3/2})$. For
  $r\le\|DG_s\|\le2r$ its diameter is $O(r)$, so a bounded number
  of balls of radius $c r$ suffice. Some scalar derivative on each
  such ball is at least $r/2$ in absolute value by the Hessian bound.
  Slicing costs $O((a/r)r^2)=O(ar)$ per ball. Use intersections with
  the inner convex box if necessary. Sum dyadically from $\sqrt a$
  to the fixed derivative bound to obtain $O(a)$.
* **$e_0,w$ real.** Use the real direction $1$ for both axes and a
  signed coefficient $\nu$ in $T h=\nu\,\mathrm{Re}\,h$.
  Equation (3) now gives $(G_s)_{hhh}=12|h|^2h/\nu$ on the imaginary
  three-space. This is precisely the third derivative of
  $(2/\nu)|v|^2v$. By polarisation the full symmetric tensors agree.
  Apply [Lemma R](radial.md) for $d=3$ to $(\nu/2)G_s$ on the nested
  balls. Its first two derivatives are bounded and the third
  derivative error can be made smaller than $\sigma_3$. This again
  gives $O(a)$.

The permitted $s$-interval has length at most $2a$. Fubini with the
bounded Jacobian proves $O(a^2)$ in every rank-one chart.

The neighbourhoods of the reference derivatives above cover the compact
annulus $1\le\|T\|\le C$. Choose a finite subcover, then the minimum
of its radii and tolerances. A separated net in $\overline B_4$ now
uses only a bounded number of these charts. Multiply the rescaled
estimate by $m^4$ to prove (2). This argument requires neither a
positive lower bound for the second singular value of $Df$ nor any
control of fourth derivatives.

## 5. Returning to the pencil

In (1) set $x=by$ and $f(y)=b^{-1}F(by)$. When the four perturbations
are frozen at zero this is

$$
 (b^{-1}D(0)+y)(b^{-1}A(0)+y)-b^{-1}C(0).
$$

Its quadratic term is exactly $y^2$. The actual entries differ from
the frozen affine entries by $O(\delta)$ in $C^3$ on the enlarged
patch by Section 2. Multiplication and inversion preserve this error
here. For inversion use $I-b^{-1}=I(b-B)b^{-1}$ and differentiate
$\partial I=-I(\partial B)I$ twice more with $|I|\le10$.
Since $1/8\le |b|\le1$, the same bounds hold after the coordinate
changes, with absolute constants. Apply (2) with radii
$\kappa/|b|,2\kappa/|b|$ and $e=882\varepsilon/|b|$.
The radii and margin range over fixed compact positive intervals,
so the tolerances can be chosen uniformly (equivalently rescale to
unit radius dividing the output by the squared radius).
For sufficiently small $\delta_*\le10^{-6}$ the patch volume is
$O(\varepsilon^2)$ in $x$.

For exponent $j=1,2$ respectively, the contribution of one original
patch is at most $C M_0^4(\xi/M_0)^j\le C\xi^j r^{4-j}$.
There are only a bounded number of patches. In the first event
$r\le3\alpha$ gives the asserted bounds. For the product event use
$j=2$ and $\xi=\tau/r$ to get $C\tau^2$ directly.

In the standard complex representation the singular values have
multiplicity two, so $|\det_{\mathbb C}Q|=(s_1s_2)^2$.
In particular the sublevel of this absolute determinant at height $d$
has volume $O(d)$, with the same uniformity.
