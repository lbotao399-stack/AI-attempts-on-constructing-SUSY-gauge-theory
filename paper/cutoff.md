# A cutoff that preserves gauge reflection positivity

[Wilson bound](regulator.md) · [Index domain](index-four.md) · [Step 5](claims.json) · [Fermion integral](sources.md)

The article asks for a smooth cutoff of positive type. The definition
[`IsCutoff`](../formal/overlay/Paper/Target.lean) requires a continuous
nonnegative class function positive at one, supported on a small ball.
We can satisfy both sets of requirements with one function.

## A concrete choice

For $g\in SU(2)$ let $t=\|g-1\|_{\rm op}$. The two conjugate eigenvalues
give $t^2=2-\operatorname{Re}\operatorname{tr}g$, a smooth class function.
Use any $0<r\le1/1000$, for example $r=2^{-68}$ for the
[all-volume index calculation](index-four.md). Let $b(g)$ be
`Real.smoothTransition` at $(r/2)^2-t^2$. The transition at $s$ is
$h(s)/(h(s)+h(1-s))$, with $h(s)=e^{-1/s}$ for $s>0$ and zero otherwise.
All right derivatives of $h$ vanish at zero since each is a polynomial
in $1/s$ times $e^{-1/s}$. The denominator is everywhere positive.

With normalized Haar measure define the cutoff by the autocorrelation

$$
c(g)=\int_{SU(2)} b(x)b(g^{-1}x)\,dx .
$$

All derivatives pass under the integral by compactness. Conjugating $x$
shows that $c$ is a class function. It is nonnegative, and
$c(1)=\int b(x)^2\,dx>0$ by positivity on a neighborhood of one.
If the integrand is nonzero, the triangle inequality gives

$$
\|g-1\|\le\|g-x\|+\|x-1\|=\|1-g^{-1}x\|+\|x-1\|<r .
$$

For arbitrary group elements $g_i$ and complex coefficients $z_i$,
with $i,j$ indexing a finite list, left invariance gives

$$
\begin{aligned}
c(g_i^{-1}g_j)&=\int b(g_i^{-1}x)b(g_j^{-1}x)\,dx,\\
\sum_{\substack{i,j\\\text{list entries}}}
\bar z_i z_j\, c(g_i^{-1}g_j)
&=\int\left|
\sum_{\substack{j\\\text{list entries}}}z_j b(g_j^{-1}x)
\right|^2dx\ge0 .
\end{aligned}
$$

This is positive type. The trace kernel
$\operatorname{tr}(g_i^\dagger g_j)$ is the Gram matrix of the matrices
$g_j$ in the Hilbert–Schmidt inner product. Products of Gram kernels
are Gram kernels of tensor products. For $\beta\ge0$, expanding the
exponential with nonnegative coefficients therefore proves positive type
of the entire one-plaquette weight
$W_\beta(g)=e^{\beta\operatorname{Re}\operatorname{tr}g/2}c(g)$.
The trace is real on SU(2). The series converges uniformly since
$|\operatorname{tr}g|\le2$.

The distinction matters. The continuous class function
$\max(0,1-t/r)(1+6t/r)$ also satisfies `IsCutoff`. Its values at
$t=0,r/2$ are $1,2$. For a two-element list consisting of the identity
and a matrix at distance $r/2$, the determinant of its kernel is
$1-2^2=-3$. Small support and nonnegativity alone do not imply positive type.

## The two reflection planes

Cut the periodic fine lattice of side $2N$ between time slices $0,1$ and
$N,N+1$. Take a bounded observable $F$ of links entirely in the positive
half. Reflect the other half into its coordinates, reversing links where
needed. Internal plaquettes give identical real weights on the two halves.
Their measures, including the internal weights, are independent copies.

At one plane let $A_e,B_e$ denote the two boundary spatial links paired by
reflection. Here $e$ runs over oriented spatial edges counted once, with
endpoints $x,y$. The temporal links across the plane give independent Haar
variables $g_x$. With the orientation chosen using
$W_\beta(u^{-1})=W_\beta(u)$, every crossing square contributes

$$
W_\beta(g_x A_e g_y^{-1} B_e^{-1}).
$$

For collections of boundary links write
$K(A,B)=\prod_{\text{boundary edges }e}W_\beta(A_e B_e^{-1})$.
It is a positive kernel by the preceding product argument.
Simultaneous vertex transformations $(gA)_e=g_x A_e g_y^{-1}$
leave it unchanged. Consequently, with product Haar measures,

$$
\int K(gA,B)\,dg
=\iint K(gA,hB)\,dg\,dh .
$$

Indeed the right side uses $h^{-1}g$ instead of $g$, with the same
measure. The double average is positive. For each finite Gram
representation it pairs the two independently averaged vectors, and
uniform limits preserve positivity. Equivalently, approximate the two
identical Haar integrals by the same finite quadrature on the compact
group and take the limit. Multiply the two plane kernels. This remains
valid for $N=1$, where both kernels read the same boundary spatial links
but the crossing links are independent.

For a continuous positive kernel on this compact configuration space the
integral against $\overline{F(B)}F(A)$ and the two identical internal
measures is nonnegative. To see this, approximate the kernel uniformly by
its values at representatives of a finite partition of small diameter.
The expression becomes a positive matrix form on the integrals of $F$
over the cells. The error is bounded by the uniform kernel error times
the squared integral of $|F|$.

This proves finite **pure gauge** reflection positivity for the stated
observables. The full integral has a gauge-dependent overlap operator
crossing the planes. Even a pointwise nonnegative Pfaffian need not be a
positive kernel between halves. Step 5 still needs the reflected fermion
and mixed-source estimate at fixed physical support.
