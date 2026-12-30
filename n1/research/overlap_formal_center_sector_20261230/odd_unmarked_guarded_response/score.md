# Joint density at a mixed list of group and Lie arguments

## 1. Statement

Use a *single* ordered list of up to six physical coarse left
directions, fixed geometry and physical tags. Write $W\ge1$ for
a common direction weight, for example $(1+\max_i d_L(i,o))^2$
on the complete reads, with the constants from extending to
a stencil included. For a connected recorded cover of size $m$
one may use $C_L(1+bm)^2$ with the anchor in the cover. At the
evaluation point take $I$ all distinct Gaussian arguments,
$H\subset I$ the union of regular hard arguments, in complete
three-real-coordinate blocks. Let $D,h$ count **real**
dimensions, $C_I=C[I,I]$, $R=C_I^{-1}$. Use the eigenvalue
bounds and, for $1\le k\le6$, the following consequence of
[guards](guards.md) on any sublist
$$
 \|\partial^k C_I\|_{\rm op}+
 \sup_e (|\partial^k\bar a_e|+|\partial^k\bar V_e|)
       \le C_L W^k t.                                                 \tag{5}
$$
There is no factor for repeating the same edge in other tests.
For the held edges $a_e=\log(U_e\bar V_e^{-1})$,
$z_e=(a_e-\bar a_e)/g$. Elsewhere $z$ stays fixed. On the compact
protections $|a_e|\le C_L t$. N (12.6), continued from real positive
$\lambda=\beta/y$ in its right half-plane, gives
$$
 K=\frac{g^{-h}}{\prod_{e\in H}j(a_e)}
       \frac{(\lambda/2\pi)^{D/2}}{\sqrt{\det C_I}}
       \exp(-\lambda z^tRz/2),\quad
 \alpha=\Re\lambda,\quad \Delta=|\Im\lambda|,\quad
 \Sigma=C_I/\alpha.
$$
Here $j$ is the normalized Haar Jacobian. This is a marginal
density with a change of variables. Using the precision restricted
from a larger inverse could change even the first derivative.

Take derivatives first at held $U_H$ and unchanged $z_{I\setminus H}$.
Evaluate at the original $z$ afterwards. Write $G$ for the region of
the above protections. For $1\le k\le6$,
$$
 \left\|1_G\,\frac{\partial^k K}{K}\right\|_{L^2(N(0,\Sigma))}
  \le {\rm Bell}_k [C_L W(1+\Delta\sqrt D)]^k
                  B(1+B)^{k-1},\qquad
 B=S\sqrt h+t\sqrt D.                                                 \tag{6}
$$
The zeroth ratio is one. Empty dimensions are allowed. Thus the
$S$ loss counts only held variables and disappears entirely in the
no-hold case. A bounded-size region with bounded $W$ and no holds has a small score
in this norm even through order six. Equation (4) in [cut](cut.md)
shows the different pointwise scale one must allow with holds.

## 2. First logarithmic derivative

For scalar $F$ of polynomial growth with smooth derivatives as
used below and $p=12$, Jensen applied to a second independent copy,
then rotation through $\pi/2$ and integration of the tangent give
$$
 \|F-\mathbb EF\|_p
 \le(\pi/2)\|N(0,1)\|_p
       \|\,|\Sigma^{1/2}\nabla F|\,\|_p .
$$
The rotated velocity is independent of the rotated point and has
covariance $\Sigma$. For complex $F$ apply this to real and imaginary parts and a factor two. For any deterministic matrix $T$
one also has $\|\,|Tz|\,\|_p\le\|N(0,1)\|_p
\|T\Sigma^{1/2}\|_{\rm HS}$ by the triangle inequality in $L^{p/2}$.

The covariance part for $M=\partial C_I$ is
$$
 F_M=\tfrac12(\lambda z^t R M R z-\operatorname{tr}RM).
$$
Its gradient costs $C_L Wt\sqrt D$ in $L^p$ and its mean has
absolute value at most $C_L\Delta Wt D$. This argument works for
$M=\partial^j C_I$ with $W^j$.

The held velocity $v=\partial z$ has a smooth extension to all
$z$ by multiplying each block by a fixed smooth radial function
of $a_e=\bar a_e+gz_e$ inside the log chart, one on a fixed
neighborhood of zero. It is zero off $H$. The derivative of the
logarithm of right translation by the moving copy is smooth there
and the constant subtraction $\partial\bar a_e$ obeys (5). Hence
$$
 |v|\le C_L WS\sqrt h,\qquad
 \|D_zv\|_{\rm op}\le C_L Wt,\qquad
 |\nabla_z\operatorname{div}v|\le C_L Wgt\sqrt h.
$$
The Jacobian of the map from old $z_e$ to new $z_e$ at the
same group argument is $j(a_e^{\rm old})/j(a_e^{\rm new})$,
by Haar invariance and translation of the mean. Its derivative
at zero path time gives $\partial\log\prod j^{-1}=\operatorname{div}v$
on $G$. Thus the remaining log derivative agrees there with
$$
 F_v=\operatorname{div}v-\lambda v^t Rz .
$$
Gaussian integration by parts on the **extension** gives
$\mathbb E F_v=(1-\lambda/\alpha)\mathbb E\operatorname{div}v$,
of magnitude at most $C_L\Delta Wt h$. Its gradient in $L^p$
costs $C_L W(S\sqrt h+t\sqrt D)$ by the product rule. This proves
the first log bound. Neither cancellation conditions on $G$ or on
a successful hard test. Such conditioning would introduce boundary
terms.

## 3. Orders two through six

All covariance-only terms linear in the highest derivative have
the form $F_M$. Each other covariance-only term contains at
least two positive derivatives of $C_I$, by
$\partial R=-R(\partial C_I)R$ and Jacobi's formula.
Its trace or quadratic form costs at most $C_L W^j t^2D$ in $L^p$.
A differentiated $z$ on $G$ has length at most $C_L W^i S\sqrt h$
in order $i>0$. With two such derivatives the price is at most
$C_L W^j S^2h$. With exactly one, the other vector can be bounded
as $(Tz)_H$ for a deterministic product of differentiated and
undifferentiated matrices. Its $L^p$ norm is at most
$C_L W^{j-i}\sqrt h$. This costs $C_L W^j Sh$ overall.
The sum of log Jacobian derivatives costs $C_L W^j t^2h$
since $\log j$ is smooth even and $a=O_L(t)$.
Together each positive log jet of order $j$ is bounded on
$G$ in $L^{12}$ by
$$
 [C_L W(1+\Delta\sqrt D)]^j B(1+B)^{j-1}.
$$
Differentiate the exponential in ordered directions. Blocks of a
set partition retain their original internal order. For $\ell$
blocks Hölder costs at most six $L^{12}$ norms and
$B^\ell(1+B)^{k-\ell}\le B(1+B)^{k-1}$. This proves (6).
Noncommuting invariant derivatives require no symmetrization.

## 4. Return and complex loss

The extra holding cutoff is one on a neighborhood of each
protector. Work inside a slightly larger compact chart and
differentiate the entire integrand, including the original
protector derivatives. The hard values are bounded Borel
functions of fixed arguments. Coarse selector extensions use the
prescribed good branch at equality. At each fixed finite list
the real part of the Gaussian precision stays uniformly positive
in a neighborhood, the held $z$ remain bounded there, and the
quadratic endpoint sum of [ratios](ratios.md) leaves a strict
margin. These facts dominate through six derivatives by an
integrable Gaussian times a polynomial with local constants.
This justifies differentiation for such products of smooth and
protected factors. Countable sums separately need majorants.

Returning to $z$ at evaluation cancels every power of $g^{-h}$
and every inverse Jacobian of the base density. Its modulus then
costs $(1+\Delta^2/\alpha^2)^{D/4}\le e^{D\Delta^2}$
against $N(0,\Sigma)$. In (6) one may use
$(1+u)^6\le 8e^{3u^2}$ for $u=\Delta\sqrt D$. Total loss
$\le8 e^{4D\Delta^2}$, with the eight taken once on a differentiated
component. When $D\le C_L(1+b)^4m$ the exponent is $o(1)m$ by the
actual band. Such a loss must come from spare cover weight.

## 5. The square root of the held dimension is necessary for lists

Here is a lower test for (6) itself on the actual real Gaussian,
without multiplying by any optional values. Use the background
(1), a collection of $r\ge6$ separated faces of the kind used in
[cut](cut.md), and just the held non-tree coordinates of these
faces. Put the same unit-speed coarse gauge direction of §3
there (speed $t'$) at all their terminal cells simultaneously.
Take the faces far enough apart that their gauge stars are
disjoint and the covariance windows miss one another. This
can be done for unbounded $r$ as the side increases, placing
them all in the flat box, for example $r$ of order $s$ on
the steps of Cut §1. Use the uniform direction weight $W=1$
since the chosen variations everywhere obey this cap.
The mixed density for the list is a product by finite range,
with $6r\le h=D\le12r$. Choose symmetric chart boxes
$G_i$ given by $|z_e|\le c_* S$ for each face, with $c_*>0$
small enough that their product lies in the protections. Let
$\mathbb P_i$ be the original one-face Gaussian and
$p_i=\mathbb P_i(G_i)$. Then $1-p_i\le C_L e^{-c_L S^2}$.

On a face write $P_i$ for the full precision on its coordinates
and $w_i$ for the vector $H$ on each of its two crossings,
zero elsewhere. The first score divided by $t'/g$ is
$$
 \ell_i(z)+O_L(g(1+|z|)^2),\qquad
 \ell_i=\lambda w_i^t P_i z.
$$
Indeed the held velocity in that time unit is
$-w_i+O_L(g|z|)$ by the right log differential. Internal
copies do not move. The conjugation derivative of the precision
is $O_L(g)$, its determinant is constant and the log Haar
derivative costs $O_L(g)$ on the chart. Thus
$\mathbb E_i\ell_i^2=\lambda w_i^t P_i w_i\ge c_L>0$
and $\ell_i$ has zero mean on $G_i$. Pairing the full first
score there with $X_i=1_{G_i}\ell_i/\|1_{G_i}\ell_i\|_2$
gives at least $c_L S$ after delay by Gaussian moments and
the tail estimate.

Use the orthonormal family indexed by $k$-subsets $J$ of
the faces consisting of
$\prod_{i\in J} X_i\prod_{i\notin J}(1_{G_i}/\sqrt{p_i})$.
Against the $k$th normalized product derivative on the
chart, each such test kills all Leibniz terms omitting
one of the chosen faces. Precisely $k!$ first-derivative
products survive. Consequently the left side of (6)
is bounded **below** by
$$
 k!\binom{r}{k}^{1/2}(c_L S)^k\prod_{i=1}^r\sqrt{p_i}
 \ \ge\ c_{L,k}(S\sqrt h)^k,\qquad 1\le k\le6,
$$
provided $r C_L e^{-c_L S^2}\le1/2$ with the tail constants
above. This holds on the indicated growing examples. The
test concerns general joint lists, which here are disconnected.
It gives no lower bound for a connected activity. In particular
many background complements vanish inside the very boxes used
to test the density score.
