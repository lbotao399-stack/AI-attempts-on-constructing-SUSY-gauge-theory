# Remote comparison with a marked insertion on the overlap trajectory

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. This addresses input 3 of
[Spin Gaussian §2](../overlap_adjoint_20261205/overlap_spin_gaussian_dec25.md)
at the derivative orders of
[Integration §§3 and 5](../overlap_adjoint_20261205/overlap_order_integration_dec26.md).
The leading constant in the differentiated estimate is fixed **before**
the choice of block side. The orders are fixed but arbitrarily large.
We give a proof using annihilation of gradients on the cover. This
avoids any choice of an exponentially local extension of the stationary
curvature map to nonclosed two-forms.

The block and notations are those of
[the fixed source, pp. 53–59, 69–73, 119–132](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf).
Use the actual fixed smoothing history of
[Stationary §1](../overlap_adjoint_20261205/overlap_occupied_stationary_dec24.md),
$J\ge6$, fixed noise stiffness $\kappa>0$, and the row hypotheses of
[Windows](window-floor.md) including the absolute bounds on the
transported presentations. These are gauge assumptions on the input
history. Only the canonical unmodified curvature metric acts on exact
curls, in the sense $\widetilde H d_1=H d_1$, with
$\mathcal J^*\mathcal J=\widetilde H$ for
$\mathcal J=(\sqrt{c_d}\,1,\ell)^t$. Use primes for the coarse level.
Rectangles used below lift to the cover. Keep all channel orientation
choices and the actual common trees. No averaging of the tree for a
fixed insertion is required.

## 1. Uniform bounds for the absolute solution

Write $A$ for the smooth **unrooted** linear minimizer of
[Gauge rows, Theorem 1 and (5)–(11)](../overlap_adjoint_20261205/overlap_gauge_rows_dec25.md),
$Q_1$ for its linear average and $K,K'$ for the fine and coarse
minimized precisions. In this section $A$ is a rectangular map.
The norm on a row is its absolute sum with exponential weight in
coarse units. An unindexed constant $C$ here is independent of the
side $L$, the level, period and ultraviolet cutoff. The quoted
bounds give
\[
  \|A\|_{\rm row}\le C/L,\qquad \|d_1 A\|_{\rm row}\le C/L^2,\qquad
  \|K'\|_{\rm row}\le C .
\]
For the last bound use (8) and Lemma 4 there. The symbol is periodic
by the diagonal recursion on real nonzero momenta, then by analyticity.
Shifting the Fourier contours inward to half the common strip gives
the claimed absolute sum with a smaller rate. The recursion (3)
is the physical counting recursion since the line multiplier is
$L r_L$ and the counting divisor is $L^4$. In that notation
$H_{ij,ij}=1/(\beta_i\beta_j e)$ by (7),(9), where $e$ in this
formula is the scalar symbol there. Expanding $d_1^* H d_1$
gives exactly (8). This checks the identification of the two
precisions, including the zero mode by continuity.

Both $K'$ and $d_1 A$ annihilate coarse gradients on the cover.
For a nonzero plane wave gradient the minimum is zero by (4).
Both terms of the minimized energy are nonnegative and $H$ is
strictly positive there, so its fine curl vanishes. Continuity
and Fourier inversion give the kernel identities. They persist
on polynomially growing site functions by absolute convergence.

Here is a useful stronger local consequence. For an output row
based over $x$, write $B=d'_0 u+b$ on the cover by taking $u$
to be the axial path integral of $B$ from $x$ in one coordinate
order. At distance $m$,
\[
 |b|\le C(1+m)\sup_{\operatorname{dist}(\cdot,x)\le m+3}|d'_1B|.
\]
Indeed sliding a final edge past each later coordinate of the path
uses one plaquette per transposition, including negative edges.
If $|d'_1B|\le h$ on the inner radius $R$, the two row bounds
therefore imply
\[
 L^2 |(d_1 A B)_i| + |(K'B)_x|
     \le C(h+e^{-cR}\|B\|_\infty) .                                 \tag{1}
\]
The fine plaquette $i$ projects to $x$, up to a bounded shift.
The proof sums the first distance moment and uses
$|d'_1 B|\le4\|B\|_\infty$ outside. It works with the periodic lift,
even for nonzero periods of $B$.

## 2. Root normalization and cancellation of the flat affine rows

On the flat branch, in the frame with mean-zero infinitesimal site
values, the pair cost in direction $a$ is proportional to
$\sum_{x,u}\operatorname{av}_{\pi}
 |f_x+I^\pi_{xu}a-f_u|^2$. The reversed paths have opposite
integrals in the order average. Differentiating in $f$ thus gives
$f_x=-\operatorname{av}_{u,\pi}I^\pi_{xu}a$.
Subtract its weighted average for the centered bond test.
In the bond mean the two frame contributions then separately
sum to zero. Its derivative on the Lie algebra is the weighted
average, by tangent projection. Returning the two frame values
at the roots to zero gives
\[
       Q_r=Q_1+d'_0\psi,\qquad \psi_y(a)=f_{Ly}-\sum_x w_y(x) f_x .
\]
The weights at the two centers are translates. For a gradient
$Q_r d_0 u=d'_0(u|_{\rm roots})$, either by telescoping or root
gauge covariance. The paths defining $\psi$ have length at most
$C_J L$ within $C_J$ coarse units. Set
\[
 \phi_x=-\psi_y(AB)-I^{\rm tree}_{Ly,x}(AB),\qquad
 A_T B=AB+d_0\phi,\qquad D=A_T-T_{\rm cp}
\]
for $x$ in cell $y$, with $T_{\rm cp}$ the copy on crossings
and zero elsewhere. Tree paths have at most $4L$ links. Thus
$\|A_T\|_{\rm row}+\|D\|_{\rm row}\le C$ at a reduced rate,
and the two maps vanish on tree edges. By the gradient identity
and the minimizer equation,
\[
          Q_r A_T=Q_1A=1-\kappa^{-1} K',\qquad d_1 A_T=d_1 A.        \tag{2}
\]

Check the subtraction of the actual output vector. Its two
linear parts are $M_f\mathcal J'd'_1B,M_n\mathcal J'd'_1B$,
where
\[
 M_f=\mathcal J\widetilde H^{-1}T\mathcal J'^*,\qquad
 M_n=\kappa^{-1/2}d_1'^*\mathcal J'^* .
\]
On real nonzero momenta let $G_l$ denote the diagonal fine
covariance in (3) of Gauge rows, $F_l$ the line and box filter,
and let $d_l$ abbreviate the fine curl at alias $l$.
In the defining dual column (8.20) the complementary term
kills $H'd'_1$ since
$H'd'_1G' d_1'^*H'd'_1=H'd'_1$. Indeed $G' K'$ differs from
the identity by a gradient by (4). The remainder is
\[
 T_l H'd'_1=L^{-4}H_l d_l G_l F_l^* K'= H_l d_l A_l ,
\]
by (5), whose added part is a gradient. Thus, also at the
harmonic point by continuity of the rows,
\[
      M\mathcal J'd'_1=(\mathcal J d_1 A,\kappa^{-1/2}K')^t .
\]
On inserting $a=DB$ the linear absolute field is $A_TB$.
The fine and noise linear parts before subtraction are
exactly this pair by (2). This proves cancellation on every
untruncated affine row. The calculation uses the same positive
coordinates in every channel. Under a signed permutation the
energy and filters transform as cochains, with the transformed
tree and predictor. Alternatively the minimizer in the tree
slice is unique by the flat reconstruction of Windows §1, so
transforming to any channel and back gives the same $A_T B$.
Deletions of zero potential rows need no comparison of their
constant terms when applying the transposed coefficient matrix.

## 3. Comparison in the real window

There is a useful cancellation even in the **relative** coordinate.
For a coarse gradient $B=d'_0 u$, $T_{\rm cp}B$ is the gradient
of the cellwise constant extension of $u$. Its rooted measurement
is $B$, and it vanishes on the trees. Both it and $A_T B$ have
zero curl and zero noise. The reconstruction in Windows §1 gives
equality, also on the cover for a finitely supported $u$ since
the reconstruction is local. Hence $D$ kills gradients. Its
uniform row bound gives, by the same axial argument as (1),
\[
                   |(DB)_e|\le C(h+e^{-cR}\|B\|_\infty).            \tag{3}
\]
In particular there is no factor growing like the diameter of
the comparison box in this leading relative displacement.

Let $r=b(x)$, $g=y^{-1/2}$, $t=g S_y$ as in Integration.
Use a remote location in the sense of the fixed source, with a
$100r$ coarse buffer from seeds and frozen links about the
**whole** tested stencil. All decisions, including the absence
queries, are retained in the support. Work in a coarse axial
gauge on a box around that stencil, held constant in each fine
cell and fixed when differentiating. The real group version of
the path proof of (1) bounds each link chord there by $C r t'$.
One transposition changes the product by at most the plaquette
chord since both left and right translations are isometric.
Use $B=\log V$ in this gauge through radius $5r$, with rectangular
zero extension by $10r$. Widths may be measured in the one-norm
using nested boxes, enlarging the outer bound by a dimension
constant inside the buffer. On the inner region,
\[
 \|B\|_\infty\le Crt,\qquad |d'_1 B|\le Ct'+Cr^2t^2 .
\]
The second inequality follows by expanding the four exponentials
of the actual plaquette. For a periodized computation take the
extension in the corresponding embedded patch and repeat it.
Neither extension beyond the inner patch nor its cutoff enters
the actual sector integration.

Use the notation $G,j,O_e$ of Windows for the completed Gram
matrix, linear source and principal window. Write
$\tau(i)=(1+d_L(i,o'))^P$, where $o'$ is the projected anchor.
For any ordered list of $m$ directions bounded by $t'\tau$
and fixed $m\le R_0$,
\[
  |\partial^m(\bar a-DB)_e|
     \le C_L(1+r)^b\,\tau(e)^m\,t(t+e^{-c_L r}).                    \tag{4}
\]
Here and below $b$ in an exponent denotes a fixed integer
depending on the orders. To see this, all positive derivatives
of $B$ at a point $i$ cost $C_m(t'\tau(i))^m$, using its own
initial vertex, the fixed gauge and logarithm on a compact
subchart. On the entire supported box each weight is at most
$C(1+r)^P\tau(e)$.

For the rows touching $O_e$ there are no freezes or clamped
values in the numerical dependencies, including the copied
coarse data, transports, predictors and subtractions. Indeed
the radius of an individual window is $r/20$ up to bounded
shifts and the truncated numerical queries of a row have
radius at most $r/50$ at late delay. On this patch first replace
the affine evaluation at $DB$ by its joint linearization in
$B,DB$. The error including derivatives is bounded by
$C_L(1+r)^b\tau(e)^m t^2$. For a local operation subtract its
value and first Taylor polynomial and integrate the second
derivative along the segment. Two factors remain, each costing
at least one $t$ even if struck, with higher jets bounded on a
fixed neighborhood. The same count holds for
$-Q_{\bar V}a$, including any $V$-dependent reversal of $a$.
A transport multiplying a vanishing local vector needs only
its constant part at linear order. Its difference is a sum
of single edge differences times bounded transports. Ordered
differentiation at a path of length $l$ costs at most a fixed
power of $1+l$ and the indicated direction weights. The
absolute exponential path bounds sum these errors. In the
remaining linear row complete the omitted path tails with
cost $C_L(1+r)^b\tau(e)^m t e^{-c_L r}$, since each cutoff
is a fixed positive fraction of $r$ at fixed $L$. This
argument uses $DB$ from the full extension on the exterior.
Section 2 cancels the completed row identically for every
variation of $B$.

Multiplying by the actual transpose preserves the two bounds
by Windows §2. In particular $(GDB+j)|_{O_e}$ satisfies the
right hand side of (4) entrywise. Identity completions see
zero on the trees. With $O=O_e$ the exact compression formula
is
\[
 (\bar a-DB)_e=
 \big[G[O,O]^{-1}\{- (GDB+j)|_O+G[O,O^c]\,(DB)|_{O^c}\}\big]_e .
\]
Use (3) of Windows for the inverse, including the order-zero
estimate there. Every chain to the exterior has length at
least $r/25$. Its exponential pays the boundary term, using
the global $C_L(1+r)^b t\,\tau(e)^m$ bound on derivatives of
$DB$. This proves (4) for arbitrary overlapping windows,
one output at a time.

## 4. Guard margins and differentiated links

At each tested non-tree coordinate take
$U_e=\exp(\bar a_e+gZ_e)\bar V_e$ in the fixed patch gauge.
All estimates at fixed $Z$ transform the fluctuation by the
same fixed color isometry. Suppose $|Z_i|\le\delta_L S_y$
on every active input in the stipulated tests, including the
full predictor, frame and connector stencils, and any enlarged
plaquette and link checks. Put
$\epsilon=C_L(1+r)^b t(t+e^{-c_Lr})$ with the constants
enlarged for these finitely many stencils at fixed $L$.
By (4) and the product Taylor estimate the difference from
$\exp((A_T B)_e)$ is bounded by
$\epsilon+C\delta_L t$. Tree links coincide. Apply (1)–(3)
and expand the deterministic plaquette and bond noise about
zero. The resulting bounds, with no growing radius in their
first constants, are
\[
\begin{aligned}
 r(U_p)&\le C L^{-2} t'+\epsilon + C_L\delta_L t,\\
 r(V_b Q_b(U)^{-1})&\le C\kappa^{-1} t'+\epsilon + C_L\delta_L t,\\
 |\bar a_e+gZ_e|&\le C t'+\epsilon+\delta_L t .
\end{aligned}
\]
In the noise bound use $B-Q_r A_T B=\kappa^{-1}K'B$.
Here $r(\cdot)$ is the group chord. All arguments of the
predictor near the identity lie in its analytic branch for
small enough $t$ at fixed $L$, as do their prescribed
enlargements. Since $t'\le2t$, choose $L$ for the fixed fine
threshold, then $W_0,c_{\rm chart}$ large, then $\delta_L$
small and the delay large. This places the first two bounds
strictly below $\delta_{\rm fine}t/2,W_0t/2$ and the last
strictly within the chart plateau. No conclusion is drawn
on an untested distant link.

For the actual derivative let $d$ be the fine distance of
$e$ from the fine anchor. At first order the two increments
of the exponential product have linear part
$D\partial B+T_{\rm cp}\partial B=A_T\partial B$.
Its bound is $C t'(1+d/L)^P$, since
\[
         d_L(i,o')\le d_L(i,e)+C+d/L
\]
and the row of $A_T$ has bounded exponential moments before
the choice of $L$. All other terms have the bound of (4)
or contain an additional factor of order $C_L(1+r)^b t
(1+|Z_e|)$ from differentiating the product relative to
its value at the identity. This holds also for the left
velocity by multiplying by the group inverse in that gauge.
At higher orders $\partial^m B$ already contains $m$
direction factors. In all product terms apart from (4)
either two differentiated factors occur or a single
higher derivative has at least two such factors.
Orthogonal return to the original gauge preserves norms.
As $e^{-c_L r}\le t$ at late delay, we get
\[
 \frac{|\partial^m U_e|}{t(1+d)^P}
 \le {\bf1}_{m=1} C\frac{t'}t
              \left(\frac{1+d/L}{1+d}\right)^P
       + C_L(1+r)^b t(1+|Z_e|)^b(1+d)^{P(m-1)},\quad 1\le m\le R_0 .
\]
The corresponding derivatives of a first left velocity
use total order $m$ including its defining direction.
The leading term is a bound on one whole direction in the
weighted supremum norm. Summing it once per original fine
coordinate would lose the uniform constant. This proves the
remote input for the marked integration. The physical source
estimates still also use the non-remote energy and connected
integration, including the corrected common frame.
