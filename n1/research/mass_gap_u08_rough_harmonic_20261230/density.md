# Curvature of the true high density

We prove the first estimate in [(2)](chart.md) on the entire enlarged
domain. We use [the relative and Schatten bounds (6)–(9)](resolvents.md).
All derivatives are real. It suffices to take two angular derivatives
in an arbitrary fixed unit direction, denoted $\partial$. We use $t$
for the interpolation parameter at fixed $B$.

## 1. The plaquette part

On a given face put $b_\square=\sum_{\ell\in\partial\square}\|B_\ell\|$.
Subtract the commuting product at $B=0$, which is identically the
identity for all angles. Each differentiated term of order $j$ gets
$j$ factors of $a$, and in the telescoped difference one residual
factor differs from the identity. Hence

$$
 \|\partial^j(U_\square-I)\|\le C a^j b_\square,\qquad j=0,1,2.
$$

The log of the single-plaquette weight is smooth on this fixed
neighborhood. Its Lie derivative vanishes at the identity by inversion
symmetry. In exponential coordinates its second derivatives are bounded
by $C(1+\beta)$, hence its first derivatives by
$C(1+\beta)b_\square$. By the chain rule each second angular
derivative costs $C(1+\beta)a^2 b_\square^2$. Bounded incidence and
Cauchy–Schwarz give

$$
 |\partial^2\log g|\le C (1+\beta)a^2 V^{1/2}\eta^2
 \le C_d(1+\beta)\eta^2. \tag{11}
$$

One fewer angular derivative would lose a factor $a^{-1}$ here.

## 2. Fixed high compression at the flat field

Use $K_Q=QAQ|_Q$ from the resolvent argument, with $Q=1-F$ fixed.
It is invertible even along the interpolation. Put
$F_Q(t,\theta)=\log|\det K_Q(t,\theta)|$. We first show

$$
 \|\nabla_\theta^j F_Q(0,\theta)\|\le C L,\quad j=2,3,\qquad L=1+\log n.
 \tag{12}
$$

The neutral block is constant. Each charged block contributes the sum
over its shifted grid, omitting the single selected point, of

$$
 f_m(p)=2\log\big(m^2+(1-m^2)c(p)^2\big).
$$

Indeed the four spin components have the same massive singular value.
Let $r_p$ be the shortest distance to zero on the momentum torus.
For $1\le k\le4$ and $r_p>0$,

$$
 |\nabla^k f_m(p)|\le C_k r_p^{-k}.
$$

For small $r_p$ the argument of the log is bounded below by
$c(m^2+r_p^2)$ for late cutoffs, its first derivative is $O(r_p)$
and all higher derivatives in use are bounded. The product rule for
logarithmic derivatives proves the claim locally, and compactness
does so elsewhere.

Each order-$j$ derivative of $f_m$ has zero torus integral by
periodicity and $m>0$. Subtract it in the form of the sum of
averages on mesh cells centered on **all** shifted grid points.
Take the omitted cell and the bounded number of cells centered
within $C_d a$ of zero, with $C_d$ larger than twice the mesh
diagonal in units of $a$. Their averages are $O(a^{-j})$ since
$j<4$. Any included samples in them obey the same bound by separation.
No sample at the omitted point is used. On every other cell,
Taylor's formula and the centered first moment give error
$C a^2 r_p^{-4}$ for $j=2$. For $j=3$ use $C a r_p^{-4}$ by
the mean value inequality. Shell counting from (6) gives
$\sum_{\rm far}r_p^{-4}\le Ca^{-4} L$.
The $j$ factors of $2a$ from physical differentiation give (12),
uniformly as the prescribed positive mass decreases.

## 3. First residual variation

For fixed $\theta$ the functional
$B\mapsto\partial_t F_Q(0,\theta)$ is real linear and invariant
under lattice translations. Translation here includes the AP seam
on spinors. It commutes with the flat Fourier projection, and
conjugates the translated link operator back to the original one.
Averaging the linear functional over the finite translation group
therefore replaces each $B_\mu$ by its mean. A constant Cartan
rotation also commutes with $Q$ and the background. Averaging over
those rotations leaves just the mean Cartan component $b_\mu T$.
Now it is the **same** angular displacement in the exact free
compression,

$$
 \partial_t F_Q(0,\theta)=\sum_\mu (b_\mu/a)\partial_{\theta_\mu}F_Q(0,\theta),
 \qquad |b_\mu|\le V^{-1/4}\eta=\eta/n.
$$

This identity holds for all angles in the domain, and the coefficients
are independent of the angles. By (12) its second angular derivative
is bounded by $C\eta L$. No invariance at the perturbed residual is
being assumed.

## 4. Two angular and two residual derivatives

We claim

$$
 |\partial_t^2\partial^2 F_Q(t,\theta)|\le C\eta^2 L. \tag{13}
$$

Jacobi's formula for log absolute determinant is the real part of
the inverse trace formula. Differentiate three more times, replacing
each differentiated inverse by $-K_Q^{-1}(\mathrm{d}K_Q)K_Q^{-1}$.
After cycling, every term is a trace of a product of $k$ blocks

$$
 (\partial^{r_i}\partial_t^{s_i} K_Q) K_Q^{-1},
 \quad r_i+s_i>0,\quad \sum r_i=2,\quad \sum s_i=2,\quad 1\le k\le4 .
$$

All combinatorial coefficients are fixed. In the full space the
blocks are $Q(\partial^{r_i}\partial_t^{s_i} A)R_Q$.
Expand each positive derivative of $D$ on its fixed Wilson contours.
Each integrand is a bounded string of Wilson resolvents and
differentiated Wilson hops, ending in one Wilson resolvent before
$R_Q$. More precisely it is a scalar multiple of a term of the form

$$
 Q\Gamma R_H H_1 R_H H_2 \cdots R_H H_j R_H R_Q ,
$$

where each $H_l$ is a positive mixed derivative of $H_W$ and
the derivative counts add up to those of the block.
This follows by differentiating the resolvent identity. All contour
lengths and resolvent bounds are fixed.

An angular derivative of a hop supplies a scalar $a$ and a bounded
matrix. A residual derivative supplies a site multiplication by
$\mathrm{ad}(B_\mu)$ in the adjoint representation, up to bounded
rotations and sign. Repeated derivatives give repeated factors.
For inverse links the order reverses, and the signed shift can
be moved past a site factor by shifting that factor's argument.
The following bookkeeping is exact for each term of the product.

1. Apart from the factor paired with $R_Q$ in each block, count each
   angular mark as one $S_4$ factor $aI$ of cost
   $a(12V)^{1/4}=O_d(1)$ and each residual mark as one $S_4$ factor
   of cost $C\eta$. Use (1) for the latter. All undifferentiated
   rotations, projections, spin matrices and Wilson resolvents
   are bounded in operator norm.
2. If the **last differentiated hop** in a block has any angular
   derivative, take one scalar $a$ from it and use
   $\|aR_Q\|_{S_4}\le C L^{1/4}$. Count every other mark in that
   hop by rule 1.
3. Otherwise that last hop has one or two residual derivatives.
   Keep the rightmost residual factor with $R_H R_Q$. After moving
   the signed shift, its site coefficient, including any rotations
   on its right, is bounded by $C\|B_\mu(x)\|$ or its translate.
   We show below that this combined factor costs $C\eta L^{1/4}$
   in $S_4$. Any preceding residual factor uses rule 1.

For rule 3 write $R_Q=G T_0$, $\|T_0\|\le2$ as in §3 of the
[resolvent estimate](resolvents.md). The Wilson identity writes
$R_H$ as $R_{H,0}$ plus or minus $R_H\Delta H R_{H,0}$.
Writing $B'$ for that last site factor and $S$ for a free signed
shift (possibly the identity), the two estimates needed are

$$
 \|B' S R_{H,0} G\|_{S_4}\le C\eta L^{1/4},\qquad
 \|B' S R_H\Delta H R_{H,0}G\|_{S_4}
 \le C\eta\,\|\Delta H R_{H,0}G\|_{S_4}\le C\eta^2 L^{1/4}.
$$

These are (7) and its hop version. This use of a free resolvent
on the **right** of the difference avoids any translation argument
on rough backgrounds.

Absorb bounded operators into their neighbours. Exactly four
$S_4$ factors remain across the entire trace and exactly two
carry $\eta$. For any four factors,
$|\operatorname{Tr}(ABCD)|\le\prod\|\cdot\|_{S_4}$ follows from
Hilbert–Schmidt Cauchy–Schwarz twice, using
$\|AB\|_{\rm HS}^2=\operatorname{Tr}(A^*A BB^*)$.
See [trace_four](RoughHarmonic/Trace.lean) and the
[ideal estimates](RoughHarmonic/Ideal.lean). Hence each integrand
is bounded by $C\eta^2 L^{k/4}\le C\eta^2 L$.
Integrating proves (13). Taylor's formula in $t$ with integral
remainder, (12) and §3 now give
$|\partial^2 F_Q(1,\theta)|\le C L$.

## 5. Return to the invariant high subspace

Use the **unnormalized** bridge $W=PF+Q_P Q$, $Q_P=1-P$.
It takes $Q$ onto $Q_P$ and is uniformly invertible by (9).
The compressed matrix $K'=QW^{-1}AWQ|_Q$ is similar to the true
high restriction. With $J_0=A-A_0$,

$$
 W^{-1}AW-A = W^{-1}(2P-1)[A,F],
 \qquad [A,F]=J_0F-FJ_0.
$$

See [the ring identities](RoughHarmonic/Projections.lean).
The fixed low plane waves give the stronger bounds
$\|J_0 F\|+\|J_0^*F\|\le Ca\eta$. Indeed any unit vector in
$F$ has site length $\le C V^{-1/2}$ and stays in $F$ under a
free Wilson resolvent or $\Gamma$. A changed hop acting on it
costs at most $C V^{-1/2}\|B\|_2\le C V^{-1/4}\eta$.
Use the sign difference as for (8). For the adjoint one can also
use $D^*=\Gamma D\Gamma$ and $[F,\Gamma]=0$.
First and second angular derivatives of $J_0$ cost $C a^j\eta$
in operator norm as already proved. Thus for $j=0,1,2$,

$$
 \|\partial^j (K'-K_Q)\|\le Ca\eta.
$$

These differences have uniformly bounded rank, including their
derivatives, because each product rule term in the commutator
formula contains the fixed $F$ of rank eight. Bounds for derivatives
of $W^{\pm1}$ follow from (9) and the inverse rule.

Write $Y=(K'-K_Q)K_Q^{-1}$. The inverse and its first two angular
derivatives have norm at most $C/a$, by (6), (8) and
$\|\partial^j K_Q\|\le Ca^j$ for $j=1,2$. Thus $Y,\partial Y$ and
$\partial^2 Y$ have norm $O(\eta)$ and bounded rank. Choose $\eta_0$
so $\|Y\|\le1/2$. The second derivative of
$\log|\det(1+Y)|$ is the real trace of

$$
 (1+Y)^{-1}\partial^2Y -
 (1+Y)^{-1}(\partial Y)(1+Y)^{-1}(\partial Y),
$$

bounded by $C\eta$ by rank times operator norm.
Finally $\log p_{\rm high}=(F_Q(1,\theta)+\log|\det(1+Y)|)/2$,
so (11) and §4 prove (2)'s curvature estimate. At no stage is
an inverse taken on the physical low cluster at zero mass.
