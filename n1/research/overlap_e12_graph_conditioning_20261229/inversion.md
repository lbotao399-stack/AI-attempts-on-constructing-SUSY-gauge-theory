# Recovering the full graph density, including short intervals

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/65f1dab44d68e0795e32594a45d3216d77240772).

Use the notation of [Space](space.md). This proves
Space (2) with all short arguments retained.
Derivatives in this note are on the resolved graph.
Keep the product Haar normalization.

## 1. Long-coordinate tail in an absolutely summable norm

Expand first only in the $m$ long coordinates. Write
$P=\prod_{i=1}^m P_i$ for the commuting projections
of [Passage §2](passage.md). Assume first $m>0$.
Every term of the long Peter–Weyl expansion is
$$
                    F(w)\,dw\,\nu(dz,dA),
$$
where $F$ is a product of matrix entries and
$\nu$ includes the inversion dimension factors.
For a fixed $r$ we bound the sum of
$\|F\|_{C^r}\|\nu\|_{\rm TV}$ over the terms outside
$P$. The use of this sum, instead of a sup norm of a
measure-valued function of $w$, permits the rotations
depending on $z$ in §2.

Group the terms by the largest representation dimension
$n$. There are at most $n^m$ dimension tuples in this
group. Each tuple has at most $n^{2m}$ entries and
the product of its dimension factors is at most
$n^m$. An ordered derivative string of length at most
$r$ costs at most $C_r n^r$, by differentiating the
symmetric power of the fundamental representation on
unit directions. Thus a bound for one entry before
the inversion factors costs at most $C_r n^D$ on
summing this group, where $D=4m+r$.

For $n>n_0$ use the smaller of [Passage (3)](passage.md)
and [Pivots (3)](pivots.md). Let
$K=\lceil\exp(y^{3/2})\rceil$ and $L=D+3$.
For sufficiently large $N$ the sum over the tail is
at most
$$
 \begin{aligned}
 &C_r K^{D+1}e^{-c y^{3/2}\log y}
           + C_L e^{C_L y^{9/8}}\sum_{n>K}n^{-3}\\
 &\hspace{12mm}\le C'_r e^{-c'_r y^{3/2}} .                       \tag{1}
 \end{aligned}
$$
In the first term $\log y$ eventually absorbs every
fixed $D+1$, and in the second $\sum_{n>K}n^{-3}
\le K^{-2}/2$. This is why a bound only by all fixed
powers of $a$ in Passage (3) was insufficient. The
powers $9/8$ and $3/2$ have strict separation.

The finite part has sum at most $C_{r,m,n_0}
\|\mu_N\|_{\rm TV}$ by direct coefficient extraction.
The series is consequently absolutely summable at
the stated orders. Its measure is the original one.
Indeed its matrix coefficient integrals agree on
every Borel set of the remaining variables by
orthogonality. The span of matrix coefficients is
dense in continuous functions of the compact long
group. This proves equality on all rectangles and
hence as measures, componentwise. For $m=0$ take
a single term $F=1$ with coefficient the original
measure itself and zero tail.

## 2. The short-coordinate step

Use one free vertex per short interval as in Space.
Let $S_g$ denote the combined vertex rotations,
$g\in G^h$. They commute at different vertices,
including at the two ends of one long product.
Choose inverse conventions in the parameters if
needed. Write
$$
            S_g(w,z)=(L_g w R_g,\ s_g z).
$$
Each long coordinate sees just its two endpoint
multipliers. On the short coordinates, for each
fixed $z$ the map $g\mapsto s_g z$ is a direct
product of translations or translations with
inversion. It is a bijection preserving product
Haar. Its inverse at $z'$ will be written
$g=\Gamma(z',z)$. All these group formulas are
smooth of fixed order on compact spaces.

By Space §2 the orbit in each variable $g_i$
lies in a fixed finite-dimensional smooth space
with measure coefficients. This holds with all
other rotations fixed since they commute. Choose
a real orthonormal basis $f_l$ of the space in
the $i$th variable, adjoining constants and taking
real and imaginary parts if necessary. The kernel
$K_i(g_i)=\sum_l f_l(1)f_l(g_i)$ reproduces evaluation
at the identity on this space. With
$K_0(g)=\prod_i K_i(g_i)$ we have exactly
$$
        \mu_N=\mathcal R\mu_N,\qquad
        \mathcal R\sigma=\int K_0(g)(S_g)_*\sigma\,dg .             \tag{2}
$$
The integral of measures here is defined by
integration of tests or on Borel sets. It uses no
norm continuity of the translates of an arbitrary
measure. The reproduction identity follows by
successive integration in the separate variables.
One may apply (2) to the **whole** series of §1
even though the single terms need not have the
orbit property.

For one term $F(w)dw\,\nu(dz,dA)$ the image by
$\mathcal R$ has density at $(w',z')$
$$
       \int_{z}
       K_0(\Gamma(z',z))\,
       F(L_{\Gamma(z',z)}^{-1} w' R_{\Gamma(z',z)}^{-1})
                                                 \,\nu(dz,dA).    \tag{3}
$$
In this formula the integral retains a measure
on $A$. For a Borel set of $A$ integrate on its
product with the $z$ space. This follows by Fubini
and the two indicated Haar changes of variables,
first in $w$ and then in $g$. For the norm on
the output coefficient the variation on $A$ of
(3) is bounded by $C\|F\|_\infty\|\nu\|_{\rm TV}$.
Indeed sum over a measurable partition in $A$
and bound by the variation on the corresponding
disjoint sets of $(z,A)$. The same argument with
differentiated integrands costs
$C_r\|F\|_{C^r}\|\nu\|_{\rm TV}$. Differentiability
and continuity hold in variation norm by uniform
convergence of the smooth difference quotients on
the compact input group at each required order.
Thus (3) can be summed using (1). For $h=0$ take
the identity for $\mathcal R$.

## 3. One fixed projection for the graph

The image under $\mathcal R$ of the finite part
of §1 takes values in a fixed finite span of
matrix coefficients on **all** coordinates with
measure coefficients in $A$. Indeed the group
functions in (3) for this part are products of
entries of bounded-dimensional representations
of the original long variables, the vertex
variables and their inverses. Expand the fixed
number of matrix products in $\Gamma,L,R,K_0$,
then decompose the finite tensor products. The
old $z$ factors go into the coefficient measures.
There is no dependence of the new finite list
on the number of sites in a long interval or on
the number of terms in the original expansion.
Call the resulting function space $V$. One may
include the constant function.

Take a product Haar projection $\Pi$ onto all
entries through a fixed dimension in each
coordinate containing this list. As a finite
sum of smooth kernels it maps measures into $C^r$
densities at norm cost at most $C_{r,V}$,
independently of their vector dimension. It fixes
$\mathcal R P\mu_N$. The remainder
$\mathcal R(1-P)\mu_N$ has $C^r$ density of norm
bounded by (1) times a fixed constant by (3).
Applying $1-\Pi$ to this last density increases
the bound by at most another fixed factor. This
proves both claims of Space (2). It also proves
them for a difference of two such families using
the common projection. The full-rank or singular
nature of any marginal over $A$ has no bearing
on the proof.

Several useful consequences follow.

* If a comparison measure $\eta_N$ has density in
  the finite span, then
  $$
       \|p_N-p_{\eta_N}\|_{C^r}
       \le C_{r,V}\|\mu_N-\eta_N\|_{\rm TV}
                         +C_r e^{-c_r y^{3/2}} .                   \tag{4}
  $$
  More generally add its own projection error.
  If $\mu_N$ converges in variation on fixed
  arguments while the tail goes to zero, the
  limit is in the span and convergence of
  densities is in every prescribed $C^r$ norm.
* A graph derivative has the sign of transposition.
  For example the action on a smooth test by $X$
  corresponds to the density $-X p_N$ with Haar
  divergence zero. The estimate of order $r+1$
  therefore controls the transposed density through
  order $r$. For a product of smooth group factors
  acting on the derivative take the derivative
  of the **product** with the density.
* The theorem extends a bound on a fixed graph
  to tests integrable in these coordinates, with
  the absolute bound in the remaining variables
  integrated in $dw\,dz$. When $A$ is absent
  it determines continuous versions of the densities
  even at specified graph values. These conclusions
  concern the resolved variables in (1) of Space.
  They impose no smoothness in a direction separating
  two copies of the same coordinate.
