# The constrained Wilson Hessian

[Step 7](claims.json) · [The crossing paths](../formal/overlay/Paper/Transport.lean) · [Discarded gluino](fluctuation.md) · [Locality](locality.md)

The gauge lattice has side $6N$. Hold fixed the polar averages `blockGauge`
on the lattice of side $2N$. Remove gauge transformations that are one
at the cell centers. In the coordinates below, the Hessian of the Wilson
action divided by $\beta>0$ along the constraint has spectrum in
$[2^{-19},25]$ whenever $\|1-U_p\|\le2^{-30}$ for every fine plaquette.
The constants are independent of $N$ and of the large Wilson loops.

This is the quadratic part of the **Wilson action**. The cutoff, the
Haar density and the determinant of the fermion integral are separate
factors. In particular no derivative of the logarithm of a vanishing
cutoff is bounded here.

## Why the tree is needed

In [the penalized form of Step 7](../formal/overlay/Paper/GaugeEnergy.lean),
take the background equal to one. Let $b>1$ divide the period, and
choose a nonconstant real function $f$ of period $b$ in each direction.
For a fixed nonzero Lie algebra element $T$ put

$$
a_{x,i}=(f(x+\hat i)-f(x))T ,
$$

where $\hat i$ is one lattice step in direction $i$. The curl is zero.
Every straight segment in the average also gives zero,

$$
\sum_{\substack{0\le k<b\\\text{successive links}}}
 a_{x+k\hat i,i}=(f(x+b\hat i)-f(x))T=0 .
$$

Thus dropping the tree would leave a nonzero null vector even here.
The [corner tree](../formal/overlay/Paper/Cells.lean) connects all
vertices of a fundamental $b$-cell, so some tree difference is nonzero.
In the centered constraint below we remove these directions by fixing
the tree links themselves.

## What the cutoff adds at the identity

Give $a_e\in\mathfrak{su}(2)$ the norm
$|a_e|^2=-\operatorname{tr}(a_e^2)/2$. At the identity $da$ is the
oriented sum around a unit square, with one square per base and
unordered axis pair.

Write the smooth cutoff as $k(s)$ with $s=\operatorname{Re}\operatorname{tr}U_p$,
$k(2)>0$. For a variation about the identity, $s(0)=2$, $s'(0)=0$,
$s''(0)=-2|(da)_p|^2$, in this norm.
Consequently the actual single-plaquette weight contributes

$$
-\left.\frac{d^2}{dt^2}\log\!\left(e^{\beta s(t)/2}k(s(t))\right)\right|_{t=0}
=\left(\beta+2\frac{k'(2)}{k(2)}\right)|(da)_p|^2.
$$

For the [Haar autocorrelation](cutoff.md), along the group curve
$e^{tT}$ with $|T|=1$, the second derivative of the cutoff is
$-2k'(2)$. Left translation is unitary on the Haar space. Differentiating
the translated bump twice and integrating by parts therefore gives

$$
2k'(2)=\int_{SU(2)}
\left|\left.\frac{d}{dt}b(e^{-tT}x)\right|_{t=0}\right|^2\,dx .
$$

Here $b$ denotes the bump in that construction. This establishes the
finite shift of the quadratic coefficient at the identity. It supplies
no bound on the logarithm near the edge of the support.

## One tree per cell

In each cell $3y+\{-1,0,1\}^4$ use the ordered paths `toCell 1` from
the center. Their prefixes are the ordered paths to the intermediate
vertices, so they give a tree with 80 edges. Set the tree links to one
by the unique gauge transformation equal to one at the center. Starting
at the root, each new vertex variable is an incoming link or its inverse
times known group factors. Its Haar measure is unchanged. For fixed
vertex variables, every remaining link undergoes left and right
multiplication. This proves the product Haar formula after tree fixing.
The block gauge field is unchanged by these transformations by
[Step 6](../formal/overlay/Paper/Step06.lean).

The squared configuration norm is the sum of $|a_e|^2$ over free
links. Extend $a$ by zero on tree links. The derivative $Q_g a$ of the block field there is the average of
the oriented sums along its 81 crossing paths. Indeed the derivative
of quaternionic normalization at one is projection onto the imaginary
quaternions, which fixes each such sum.

## Two path comparisons

A patch for the coarse bond $(y,i)$ contains the internal links of the
two cells and the 27 positive $i$-links crossing their common face.
Keep only the face for that bond, including when the other face joins
the same two cells. Write $M$ for the largest norm of a curl $da$ on a
square in the patch.

* For an internal edge append it to the tree path to its tail. Moving
  the last step into axis order takes at most three adjacent swaps.
  A step followed by its opposite cancels. The remaining tree path
  has zero sum. Thus $|a_e|\le3M$.
* Write $S$ for the three straight positive $i$-steps from center to
  center. Each path `crossing i d` is a tree path, three $i$-steps
  and the reversed translated tree path. Commuting the three steps
  through the path costs at most $3\cdot3=9$ swaps, since an $i$-step
  commutes with itself or its inverse by cancellation. The path sum
  differs from the straight sum by at most $9M$.
* For a given crossing edge, let $u,v$ be the ordered transverse
  displacements before and after axis $i$ in the tree order. The path
  with tree legs and this single crossing has word
  $u\,i\,v\,i\,v^{-1}\,i\,u^{-1}$, where the inverse reverses the
  walk. It costs $|v|+3|u|\le9$ swaps to reduce it to $S$, with
  $|u|,|v|$ here counting steps. Its sum equals $a_e$.

Each swap uses one square in the patch. For the second comparison an
initial or final longitudinal displacement can first be canceled or
combined with the straight segment when they become adjacent. All
longitudinal positions stay between $-1$ and $4$ relative to the first
center. The transverse coordinates stay in their cells. Averaging the
second comparison and using the third gives

$$
|a_e|\le18M+|(Q_g a)(y,i)|
$$

for a crossing edge. For an internal edge use its own cell and the
patch in the edge direction. At most 81 outgoing fine edges are
assigned to a given patch. A given square belongs to at most eight
patches since a vertex in it belongs to a single cell with eight incident
coarse bonds. Charging a maximum to the sum of squares in the patch
therefore gives, on $\ker Q_g$,

$$
\|a\|^2\le18^2\cdot648\,\|da\|^2=209952\,\|da\|^2,\qquad
\|da\|^2\le24\|a\|^2 .
$$

The upper bound counts four terms per square and six squares per edge.
The Wilson action with its constant removed is
$\beta\sum_{\substack{p\\\text{fine squares}}}(1-\operatorname{Re}\operatorname{tr}U_p/2)$.
Its quadratic term at one is $\beta\|da\|^2/2$.

## A separate frame on each patch

Now let $\delta\le2^{-30}$ bound the doublet plaquette distance. Use
left exponential coordinates $e^{a_e}U_e$. Let $d_U a$ be the list
$\dot U_p U_p^{-1}$ of plaquette derivatives and $Q_g(U)a$ the list
$\dot H H^{-1}$ for block links $H$, with the dot denoting variation in
direction $a$. These are imaginary quaternions. The Euclidean quaternion
norm equals the doublet operator norm since $q^\dagger q=|q|^2 1$.

In one patch rotate the frames at the two centers independently, constant
within each cell, to make the straight transport one. All tree links
stay one. The preceding swaps now cost $\delta$ each in norm by unitarity.
Thus each internal link is within $3\delta$ of one, every crossing link
within $9\delta$, and each of the 81 path transports within $9\delta$.
Write $F$ for their arithmetic mean. Then

$$
|F-1|\le9\delta,\qquad |F|\ge1-9\delta>\tfrac12,\qquad
H=F/|F|,\qquad |H-1|\le18\delta .
$$

The exceptional branch of `blockGauge` is absent. Nothing requires the
frames of different patches to agree. Their rotations act orthogonally
on all input and output velocities.

Write $A$ for the maximum of $|a_e|$ in this patch. For a product of $m$
links or inverses, the derivative is a sum of $m$ terms. Each has one
velocity and $m$ unit factors, including the link at the varied position.
Replacing all unit factors by one costs at most $9m^2\delta A$ in the
sum. Inverses put the negative velocity on the right. The four-link
curl and paths of at most eleven links give

$$
\begin{aligned}
|(d_Ua)_p-(da)_p|&\le(9\cdot4^2+4)\delta A\le150\delta A,\\
|\dot F-(Q_ga)(y,i)|&\le9\cdot11^2\delta A,\\
(Q_g(U)a)(y,i)&=|F|^{-1}\operatorname{Im}(\dot F H^{-1}),\\
|((Q_g(U)-Q_g)a)(y,i)|
&\le2(9\cdot11^2+18\cdot11+9\cdot11)\delta A
\le3000\delta A .
\end{aligned}
$$

All comparisons with the identity are in this patch's frame. For
$Q_g(U)a=0$ the resulting bound on each assigned edge is

$$
|a_e|\le18\max_{p\ \text{in patch}}|(d_Ua)_p|+6000\delta A .
$$

An input link also belongs to at most eight patches. Sum using the
triangle inequality for the array of edges and $\sqrt{648}<26$.

$$
(1-26\cdot6000\delta)\|a\|\le26\cdot18\|d_Ua\|,
\qquad
\|a\|\le512\|d_Ua\|.
$$

The upper estimate $\|d_Ua\|^2\le24\|a\|^2$ holds by unitarity.

## Curvature of the constraint

A tangent bound alone need not bound the Hessian on a curved fiber.
For a coarse velocity $w$ let $Rw$ put $w(y,i)$ on all 27 crossing
edges of that bond and zero on internal edges, using left coordinates
at the first cell. Each averaging path crosses that face exactly once.
Thus $Q_g R=1$ at the identity and $\|R\|=\sqrt{27}$. The patch estimate
applies to each diagonal block of $Q_g(U)R$ since no other crossing
face enters. Consequently

$$
\|Q_g(U)R-1\|\le3000\delta<\tfrac12,\qquad
Q_g(U)Q_g(U)^\dagger\ge\tfrac1{108}1 .
$$

The second bound follows by applying the adjoint of the right inverse
$R(Q_g(U)R)^{-1}$, of norm at most $2\sqrt{27}$. Also
$\|Q_g(U)\|\le22\sqrt8$, by $|\dot F|\le11 A$.

At each background and $a\in\ker Q_g(U)$, follow the curve of links
with exponential coordinate $t a+R b(t)$, requiring the block field
to stay fixed. The equations per coarse bond are

$$
|F(0)|^{-1}\operatorname{Im}(F(t)H(0)^{-1})=0 .
$$

The real part stays positive near zero. The derivative in $b$ is
$Q_g(U)R$, so the implicit function theorem gives $b(0)=b'(0)=0$,
taking the solution through the origin. This constructs a chart on
the fiber, using the same correction for each tangent direction.

**At most three links can vary in each crossing path.** Both tree
legs stay fixed at one. A straight step that lies on the tree also
has zero velocity. For the path with offset $d\in\{-1,0,1\}^4$,
differentiate the three remaining factors twice along $t a$ with
the correction set to zero. Each factor contributes a square of its
velocity norm, and each pair contributes twice the product. The norm
of the result is bounded by

$$
\left(\sum_{\substack{0\le r<3\\\text{straight steps}}}
 |a_{3y+d+r\hat i,i}|\right)^2
\le 3\sum_{\substack{0\le r<3\\\text{straight steps}}}
 |a_{3y+d+r\hat i,i}|^2 .
$$

In the second derivative of the constraint the other term is
$Q_g(U)R b''(0)$. The inverse of its coefficient and the scalar
$1/|F(0)|$ each cost at most two. Averaging the paths gives

$$
\begin{aligned}
|b''(0)(y,i)| &\le
 \tfrac{12}{81}\sum_{\substack{d\in\{-1,0,1\}^4\\\text{cell offsets}}}
 \sum_{\substack{0\le r<3\\\text{straight steps}}}
 |a_{3y+d+r\hat i,i}|^2,\\
\sum_{\substack{y,i\\\text{coarse bonds}}}|b''(0)(y,i)|
 &\le\tfrac{36}{81}\|a\|^2=\tfrac49\|a\|^2 .
\end{aligned}
$$

For fixed $i$ the starts $3y+d$ enumerate the fine torus once.
Translation by $r\hat i$ preserves that count, even at $N=1$.

For a plaquette,
$1-\operatorname{Re}\operatorname{tr}U_p/2=|U_p-1|^2/2$.
Its second derivative contributes $|(d_U a)_p|^2$
and a remainder of absolute value at most $\delta|\ddot U_p|$.
For the terms quadratic in $a$, four factors per plaquette and
six plaquettes per link give $24\|a\|^2$ after summing the norms.
Each $b''(0)(y,i)$ acts on 27 crossing links, each in six plaquettes.
For the constrained Hessian $K$ of the Wilson action divided by $\beta$,

$$
\begin{aligned}
|\langle a,Ka\rangle-\|d_Ua\|^2|
 &\le(24+6\cdot27\cdot\tfrac49)\delta\|a\|^2=96\delta\|a\|^2,\\
2^{-19}&\le512^{-2}-96\delta,\qquad 24+96\delta\le25,\\
2^{-19}\|a\|^2&\le\langle a,Ka\rangle\le25\|a\|^2 .
\end{aligned}
$$

[The Lean calculation](../formal/overlay/Paper/Straight.lean) checks
the translated cell partition, the straight-path sum and the scalar
spectral estimate given the displayed tangent and derivative bounds.
The differentiation of the nonlinear constraint is a written proof.

At a constrained critical point
this is the intrinsic second variation. Elsewhere the chart specifies
which Hessian is meant and there is also a linear term.

## Propagator and local determinant

Write $Q_g(U)$ in the following formulas as the block derivative and
let $P$ project orthogonally onto its kernel,

$$
P=1-Q_g(U)^\dagger[Q_g(U)Q_g(U)^\dagger]^{-1}Q_g(U).
$$

The derivative uses a fixed patch. Its Gram matrix has spectrum in
$[1/108,22^2\cdot8]$. Thus $P$ has the [three local sums](locality.md).
The second variation before restricting $a$ is a sum over individual
squares and the second derivatives of the patch corrections. These
form a bounded finite-range matrix since the correction solves a
separate three-dimensional linear equation on each face. Extend its
compression by one on the orthogonal complement, calling the extension
$\widehat K$. It has the same three bounds and spectrum in $[2^{-19},25]$.
The inverse argument gives local bounds for the following propagator
and for both logarithms in the Gaussian factor,

$$
\begin{aligned}
&\beta^{-1}P\widehat K^{-1}P,\\
&\left(\frac{2\pi}{\beta}\right)^{\dim\ker Q_g(U)/2}
\exp\!\left[
-\tfrac12\operatorname{Tr}\log\widehat K
-\tfrac12\operatorname{Tr}\log(Q_g(U)Q_g(U)^\dagger)
\right].
\end{aligned}
$$

The factor uses tangent Euclidean volume and the delta constraint in
orthonormal coarse coordinates. Indeed diagonalize the positive quadratic
form on the kernel, and on the normal space change variables by the
block derivative. The latter Jacobian is the product of its positive
singular values. With unit Haar measures there is in addition the
constant ratio of the coarse and fine free group volumes in these
metrics. The formula gives the centered quadratic factor. Completing a
linear term adds its separate exponential. Taking a trace preserves
the support sum per site. The logarithm follows by integrating the
inverse along the segment from one as in the [fermion calculation](fluctuation.md).
All local inputs here have uniformly bounded derivatives of every fixed
order on a slightly enlarged cap by the explicit denominator bounds.

These estimates concern the leading constrained Gaussian of one Wilson
step. They do not cover the interaction generated at the next scale,
or bound the error in replacing the full integral by that Gaussian.
