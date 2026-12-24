# The interaction between swaps of rough components

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15 and C17. Li Botao, operator. OpenAI Codex
GPT-6 /root, 24 December 2026 UTC.
Use [the frozen components and (2)–(3)](overlap_hard_correlations_good_dec24.md)
at **27118793251e0a4c9f0fb6d8ee1c1d601635d876**.
All estimates in §§1–2 are conditional on the coarse array,
frozen set and the unordered restrictions. Empty sums vanish.

## 1. Eliminating the product of balls

Let $Z(\sigma)$ be the integral of $e^{-V_\sigma}$
on the remaining balls including all fixed face factors.
Use the same reference as in the disintegration. A
factor solely in the frozen Haar densities can be included
since its product for opposite assignments is constant.
Let $\sigma$ assign the first history, with one sign
per component $I_i$. The second uses $-\sigma$.
The conditional sign probability is proportional to $e^W$,
$$
                 W(\sigma)=\log Z(\sigma)+\log Z(-\sigma).
$$
Use $\Delta_i$ for change from minus to plus at sign $i$.
Uniformly in all other choices,
$$
 \boxed{\displaystyle
   \|\Delta_i\Delta_j W\|_\infty\le
       C\beta\sum_{\substack{x\in I_i,\ y\in I_j\\\mathrm{cells}}}
                         e^{-c d(x,y)}\qquad(i\ne j).}              \tag{1}
$$
In fact [kernel differences (2)](overlap_hard_correlations_kernels_dec24.md)
give
$$
 \begin{aligned}
  |\Delta_i\Delta_j V|&\le C\sum_{x\in I_i,\ y\in I_j\ {\rm cells}}
                                      e^{-c d(x,y)},\\
  |\nabla_e\Delta_i V|&\le C\beta\sum_{x\in I_i\ {\rm cells}}
                                      e^{-c d(e,x)} .
 \end{aligned}
$$
No face has two distinct frozen components, and a face
differentiated in a remaining variable is strictly inside
the collar. Terms on frozen faces, however large, have
zero mixed change and zero remaining gradient.

Interpolate the four real potentials at signs $i,j$
bi-affinely with parameters $s,t\in[0,1]$, using the
four corner probabilities of two independent Bernoulli
choices as coefficients. For the resulting $V$,
$$
 \partial_s\partial_t\log\int e^{-V}
       =-E_V\partial_s\partial_t V+
                       \operatorname{Cov}_V(\partial_s V,\partial_t V).
$$
The first derivative in either variable is a convex
combination of the corresponding two differences.
Apply (3) of the ball calculation to the covariance.
The double sum over the remaining links of
$e^{-c d(x,e)-\alpha d(e,f)-c d(f,y)}$ is at most
$C'e^{-c'd(x,y)}$, by retaining half the exponent for
the triangle inequality. Integration on the two
parameter intervals gives (1) for both terms of $W$.
This operation interpolates positive densities by their
logarithms and never joins the link values of two sectors.

For a single-history function $F$ write $F_\sigma$
for its restriction, $M_F(\sigma)=E_{V_\sigma}F_\sigma$.
Suppose there are deterministic nonnegative weights
$L_F(x)$ on cells satisfying, at all assignments,
$$
 \begin{aligned}
   \operatorname{Lip}_e F_\sigma &\le L_F(x(e)),\\
           |\Delta_i F|&\le\sum_{x\in I_i\ {\rm cells}} L_F(x).
 \end{aligned}                                                       \tag{2}
$$
Here $x(e)$ is the starting cell of a hard link,
and the second bound uses common remaining coordinates.
Dependence on the fixed coarse links is unrestricted.
Interpolating one potential difference as above and
holding one test fixed inside the covariance gives
$$
 \|\Delta_i M_F\|_\infty\le C
    \sum_{\substack{x\ {\rm cell},\ y\in I_i\\\mathrm{cells}}}
                               L_F(x)e^{-c d(x,y)} .                 \tag{3}
$$
Indeed first pay the direct difference from (2). The
other term is an integral of a covariance with
$\Delta_i V$. The $1/\beta$ in (3) of the ball calculation
cancels the $\beta$ of the gradient. In particular the
bound has no factor given by the volume of the exterior.

## 2. An even expansion with independent upper bounds

Order the components. Start with all signs plus and
change them to the specified signs in order. The increment
for $i$ depends only on signs up through $i$. In that
increment introduce the earlier signs successively from
plus in order of increasing distance $d(I_i,I_j)$,
breaking ties deterministically. Its initial one-sign
term becomes constant on averaging with the global
sign reversal. Since $W$ is even, this averaging gives
an exact representation
$$
               W=\mathrm{constant}+
                 \sum_{j<i\ {\rm component\ pairs}} w_{ij}
$$
in which every $w_{ij}$ is even, involves only $i$
and predecessors of distance at most $d(I_i,I_j)$
from $I_i$, and has norm at most the right hand side
of (1). Indeed each change is a mixed finite difference
or zero, evaluated with some other signs fixed plus.
The even average preserves its bound.

Subtract each minimum and write its exponential as
$1+u_{ij}$, with $0\le u_{ij}\le e^{2\|w_{ij}\|_\infty}-1$.
Given the signs, activate the pair with probability
$u_{ij}/(1+u_{ij})$, independently. The marginal sign
law is unchanged. Conditional on the active family,
its density is proportional to the product of the
active $u_{ij}$, each on its own list of signs. Thus
one can flip all signs in any connected component
of the active lists. The probability is invariant
under every such flip, separately. Inactive factors
leave no dependence. Even many-sign interactions
are included in this assertion.

Using the same independent uniforms, dominate the
active family by independent activations at probabilities
$\min(1,2\|w_{ij}\|_\infty)$. For each center $i$ let
$r_i$ be the largest distance in its dominating list,
zero for an empty list. Conditional on the frozen data
these radii are independent and
$$
     \Pr(r_i\ge l)\le C\beta |I_i|e^{-c l}\qquad(l\ge1).             \tag{4}
$$
Sum (1) over qualifying $j$, using disjointness and
the exponential tail around each $x\in I_i$. Put
$D_i=\{x:d(x,I_i)\le r_i\}$. Every sign in an active
list at $i$ has its component meeting $D_i$.
Connectivity of the active lists implies connectivity
in the graph joining intersecting $D_i$.
The converse is not used.

## 3. Averaging the component graph

Uncondition all the coarse and frozen data by the actual
pair law of the ball calculation. For two prescribed cells
$y,z$, let $\mathcal C(y,z)$ be the event that both are
frozen and their components are connected in the
dominating graph, allowing the same component. We claim
$$
          \boxed{\displaystyle
       \Pr(\mathcal C(y,z))\le C e^{-c\beta^{2/3}-c d(y,z)} .}       \tag{5}
$$
For any prescribed disjoint sets $I_1,\ldots,I_l$ to
occur as distinct exact components, their union of size
$b$ must contain at least $b/C_{20}$ marked cells, where
$C_{20}$ bounds a 20-ball volume. Indeed every contributing
mark lies in its own neighborhood, connected within that
component. Sum over subsets of the union and apply
[masks (5)](overlap_hard_correlations_masks_dec24.md) for
the two histories. This costs at most $e^{-c\beta^{2/3} b}$.
The probability with specified radii is bounded further
by the product of (4), using the upper bound $C\beta |I_i|$
also at radius zero. The ordering labels need not be
specified in this probability. Condition on the data
and take (4) at each of the prescribed sets.

On the event take a simple path of $l\ge1$ components
in the dominating graph, starting at $y$ and ending
at $z$. Write $b_i=|I_i|$. A component of size $b_i$
has diameter at most $4(b_i-1)$, and the successive
distances are at most $r_i+r_{i+1}$. Thus
$$
              d(y,z)\le4\sum_{i\ {\rm path}} b_i+
                               2\sum_{i\ {\rm path}} r_i .
$$
There are at most $C^{b_i}$ connected shapes containing
a prescribed cell, by the walk around a doubled spanning
tree for adjacency through distance four. After $I_i$
the next starting cell can be chosen in at most
$C b_i(1+r_i+r_{i+1})^4$ ways. For a small $\lambda>0$
pay $e^{\lambda d(y,z)}$ with the displayed diameter
estimate. The weighted sum over paths is then at most
$$
 \sum_{l\ge1\ {\rm path\ lengths}}\left[
     \sum_{\substack{b\ge1,\ r\ge0\\
                      \mathrm{sizes\ and\ radii}}}
       (C')^b\beta b^2(1+r)^8
           e^{-(c\beta^{2/3}-4\lambda)b-(c-2\lambda)r}
                                    \right]^l
        \le C'' e^{-c'\beta^{2/3}} .
$$
This proves (5). Only the simple path uses the product
of the radii bounds. Multiplying probabilities for
intersecting paths or for different signs of the same
component would not be justified.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
