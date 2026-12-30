# A sublevel lemma for perturbations of the radial cubic

This lemma handles the rank-one real derivative in [the pencil proof](proof.md).
All derivatives and volumes are real. Use Euclidean operator norms for
multilinear maps. Write $B_R$ for the open ball about zero, $|S|$ for
Lebesgue measure, and $P_d(x)=|x|^2x$ on $\mathbb R^d$.

**Lemma R.** For $1\le d\le3$ there is $\sigma_d>0$ with the following
property. Given $K<\infty$ there is $C_K<\infty$ such that, for
$G\in C^3(B_2,\mathbb R^d)$ satisfying

$$
 \max(\|DG\|_\infty,\|D^2G\|_\infty)\le K,\qquad
 \|D^3(G-P_d)\|_\infty\le\sigma_d,
$$

one has, for every $e>0$,

$$
 |\{x\in\overline B_1: |G(x)|\le e\}|\le C_K e^{d/3}.
$$

The constant term is unrestricted. Fixed inner and outer radii with a positive
margin are equivalent, by a translation, a finite cover and the scaling
$G(p+Lx)/L^3$. The smallness of the third derivative error is unchanged.
The exponent is attained by $P_d$ at zero.

## 1. Localising without summing over Hessian sizes

Use induction on $d$. In dimension one $G'''\ge 5$ for $\sigma_1\le1$.
If the sublevel has length $l>0$, it contains four points at pairwise
distance at least $l/8$ (three excluded intervals of that radius remove
less than $l$). The leading coefficient of the interpolating cubic has
absolute value at most $4e(8/l)^3$ by Lagrange interpolation, and at
least $5/6$ by three applications of Rolle's theorem. This proves the base.

Let $d=2,3$ and assume the lower dimensions. We may take $0<e<1$.
On the nonempty compact sublevel in the statement choose $p$ minimising

$$
 m(x)=\max\{\|DG(x)\|^{1/2},\|D^2G(x)\|\},\qquad M=m(p).
$$

For a second point $p+h$ of this sublevel, Taylor's theorem gives

$$
 (1-\sigma_d/6)|h|^3\le 2e+M^2|h|+\tfrac12 M|h|^2 .
$$

Indeed the pure cubic term is $P_d(h)$ of norm $|h|^3$. For $\sigma_d\le1$
we have $|h|\le4\max(M,e^{1/3})$. If $M\le e^{1/3}$ we are done. Otherwise
use $x=p+Mu$, $H(u)=G(p+Mu)/M^3$, $a=e/M^3\in(0,1)$.
The rescaled set $S$ lies in $\overline B_4$, and on it

$$
 |H|\le a,\qquad \max(\|DH\|^{1/2},\|D^2H\|)\ge1.
$$

The derivatives through order three of positive order are bounded by an
absolute constant on its radius-one neighbourhood intersected with the
rescaled domain. This follows by integrating the third derivative from
$u=0$, where the first two bounds are one. The error in $D^3$ stays at
most $\sigma_d$. The available margin is at least
$1/\max(1,K,\sqrt K)$. It suffices to show $|S|\le C_K a^{d/3}$.

## 2. The Hessian charts

We give the local estimate with nested balls of fixed radii. Their sizes
can depend on $K$ and on the reference Hessian below. They are independent
of $a$ and of any modulus of continuity of $D^3H$.

Where $\|DH\|$ exceeds a fixed positive threshold, some scalar directional
derivative stays bounded away from zero on a ball of fixed radius, by
the $D^2H$ bound. Slicing there gives $O(a)$ per ball. At the other
points of $S$ the Hessian has norm at least one. Fix a reference symmetric
bilinear tensor $A$ in the compact range $1\le\|A\|\le C$ and set

$$
 U=\{v:A[v,\cdot]=0\},\quad W=U^\perp,\quad k=\dim W\ge1,\quad n=d-k.
$$

In a chart write $u=(z,y)\in U\oplus W$ after translating the centre.
Take a linear map $L$ from the space of derivative matrices to $W$,
a left inverse of $w\mapsto A[w,\cdot]$ on $W$. Put $F=L(DH)$.
On a sufficiently small ball with $\|D^2H-A\|\le\gamma$ we have

$$
 \|D_yF-I_W\|+\|D_zF\|\le C_A\gamma,\qquad \|D^2F\|\le C_A.
$$

Here and below $C_A$ is bounded independently of the eventual small
$\gamma$ and of $\sigma_d\le1$. Choose $\gamma$ first for this $A$.
On a smaller box the zeros of $F$ form a graph $y=Y(z)$ with

$$
 |y-Y(z)|\le 2|F(z,y)|,\quad
 \|DY\|\le C_A\gamma,\quad \|D^2Y\|\le C_A.
 \tag{1}
$$

For detail, take $\|D_yF-I_W\|\le1/4$, $\|D_zF\|\le1/4$.
Choose a product box of radius $R$ inside the ball, requiring
$|F(0,0)|\le R/4$ by taking the derivative threshold sufficiently small.
For $|z|\le R$, $y\mapsto y-F(z,y)$ is a contraction of the closed
$W$-ball of radius $R$ into itself. The derivative bounds in (1) follow
by differentiating $F(z,Y(z))=0$ twice. We estimate $S$ in the inner
box of radius $R/8$, leaving space for neighbourhoods and for smoothing.
If $n=0$ the graph is a single point.

These choices are uniform in the following order. For each $A$ choose
a tolerance small enough for (1) and Section 3. Use a finite cover of
the compact reference range by the half-tolerance neighbourhoods.
The bound on $D^3H$ supplies fixed chart radii for the remaining tolerances.
Take the minimum of the finitely many derivative thresholds and third
derivative error tolerances. Cover the bounded set $S$ by a bounded
number of inner charts centred at its points, using a separated net.
This procedure allows small nonzero singular values of the Hessian to
vary through zero. The rank $k$ always refers to the reference tensor.

## 3. How much of the graph can be used?

For $\sqrt a\le r\le r_0$, with $r_0$ a sufficiently small fixed constant,
let $E_r$ consist of points in the inner chart with $|H|\le a$ and
$\|DH\|\le 2r$. We prove the neighbourhood bound

$$
 |E_r+B_r|\le C_A r^{k+2n/3}. \tag{2}
$$

The volume constant in (2) may depend on the chosen chart radii.
For the derivative estimates (3)–(5) and the third derivative of $J$,
fix the bump profile and $c$ once. The constants use only the uniform
jet bounds, the reference tensor $A$ and its chosen left inverse $L$.
Indeed (1) uses a fixed contraction factor, and the smoothing below
only rescales bumps by the local length $h$. Thus the tolerances for
$\gamma$ and $\sigma_d$ can be chosen before shrinking $R$, then
$r_0$, to make $h$ and $\sqrt r$ small and keep the required margins.

By (1)
the points are within $C_A r$ vertically of the graph. If $n=0$ this
proves (2). Otherwise let $T$ be the closure of their projection to $U$,
assumed nonempty, and put $X(z)=(z,Y(z))$. Along the vertical segment
use Taylor's theorem and the small derivative at the given point. Thus
on $T$,

$$
 |H(X(z))|\le C_A r^2,\qquad \|DH(X(z))\|\le C_A r .
 \tag{3}
$$

The graph is only $C^2$. We give details of a smoothing step to justify
applying the $C^3$ induction hypothesis. Set $d_T(z)=\mathrm{dist}(z,T)$,
$h(z)=c(\sqrt r+d_T(z))$ with a small fixed $c>0$. On the box $|z|<R/2$
there is a smooth $\widetilde Y$ satisfying

$$
 |\widetilde Y-Y|\le C_A h^2,\quad
 \|D\widetilde Y-DY\|\le C_A h,\quad
 \|D^2\widetilde Y\|\le C_A,\quad
 \|D^3\widetilde Y\|\le C_A/h .
 \tag{4}
$$

Here is a construction. Take a maximal disjoint family of balls centred
in that box with radii $h(z_i)/10$. It is finite since $r>0$. The balls
of radii $h(z_i)/2$ cover, since $h$ has Lipschitz constant $c\le1/10$.
The balls of radii $h(z_i)$ have bounded overlap by packing, as meeting
radii are comparable. Use smooth bumps equal to one on the half balls
and supported on the full balls, divided by their sum. The derivatives
of order $j\le3$ of the partition are bounded by $C_j h(z)^{-j}$.
Blend the first-order Taylor polynomials of $Y$ at $z_i$ with this
partition. On each support the error in value is $O_A(h^2)$, and in
derivative $O_A(h)$. Subtracting the affine Taylor polynomial at the
evaluation point before differentiating the blend proves (4).
We can shrink $R$ and $r_0$ to keep all evaluations inside the chart.

Let $\widetilde X(z)=(z,\widetilde Y(z))$ and
$J(z)=\pi_U H(\widetilde X(z))$, using the same orthogonal subspace
in input and output. On $T+B_r^U$, (3), (4) and Taylor's theorem give
$|J|\le C_A r^2$. Indeed the displacement from a point of $X(T)$ is
$O_A(r)$ and the first derivative there is $O_A(r)$. On the whole
half box we have

$$
 \|DH(\widetilde X(z))\|
 \le C_A(r+\gamma d_T(z)+h(z)^2).
 \tag{5}
$$

To see this, differentiate $DH$ along $X$ from a closest point of $T$.
The derivative is $D^2H[DX,\cdot]$, of norm $O_A(\gamma)$ since
$A[U,\cdot]=0$ and (1) holds. The final displacement costs $O_A(h^2)$.

In $D^3J$ the term with three first derivatives of $\widetilde X$ differs
from $D^3P_n$ by $O_A(\sigma_d+\gamma+h)$, because $P_d$ restricts
to $P_n$ on $U$. Each of the three terms containing $D^2H$ and
$D^2\widetilde X$ is $O_A(\gamma+h)$ by the same kernel identity.
The remaining term is bounded by (4) and (5), by
$C_A(\sqrt r+\gamma+h)$ with $c$ fixed. Thus we can ensure

$$
 \|D^3(J-P_n)\|\le\sigma_n
$$

by taking $\gamma,\sigma_d,R$ and then $r_0$ sufficiently small.
The bounds on $DJ,D^2J$ are uniform. The induction hypothesis on nested
balls now gives $|T+B_r^U|\le C_A r^{2n/3}$. This is also valid for
a threshold $C_A r^2$ by absorbing the fixed constant. The fibres of
$E_r+B_r$ over this set lie within $C_A r$ of the graph by (1),
proving (2).

## 4. Recovering the volume

For $\|DH\|\le\sqrt a$ use (2) at $r=\sqrt a$, which costs
$O_A(a^{d/3+k/6})$. For $r\le\|DH\|\le2r$ with $r\ge\sqrt a$,
take disjoint balls of radius $c_0 r$ centred on this part of the set,
with triples covering it. On each triple a scalar directional derivative
has a fixed sign and size at least $r/2$, choosing $c_0$ from the uniform
Hessian bound. Each triple contributes at most $C(a/r)r^{d-1}$ by slicing.
The disjoint balls lie in the neighbourhood in (2). Thus one dyadic
scale costs at most

$$
 C_A a\,r^{k+2n/3-2}=C_A a\,r^{(2d+k)/3-2}.
$$

Use $r=2^j\sqrt a\le r_0$. Larger derivatives use the first-derivative
argument on fixed balls. If $\sqrt a>r_0$, bounded volume suffices.
For $d=3$ the exponent of $r$ is $k/3>0$, giving $O_A(a)$.
For $d=2$ the sum is $O_A(a^{5/6})$ for $k=1$ and
$O_A(a(1+|\log a|))$ for $k=2$. Both are $O_A(a^{2/3})$.
Finally multiply by $M^d$ to get $C_K e^{d/3}$.

This proof uses the approximation of the third derivative on the whole
outer ball. A bound on the first two derivatives alone cannot supply
that step.
