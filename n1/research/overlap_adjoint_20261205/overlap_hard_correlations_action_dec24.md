# The coarse Hessian and every fixed connected source coefficient

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15, C17 and B08.5. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the cumulant bounds and recursion (1)–(5)](overlap_hard_correlations_trees_dec24.md)
through **6524a58de0bb74f2ebef2ba7816c0c8d82af0630**.
All orders here are fixed before the cutoff and the periods
vary. Keep $0\le m\le1$. Write $\mathcal Z$ for the actual
body density relative to coarse probability Haar, with
all constants of [first lift (1)](overlap_hard_correlations_target_dec24.md).
Let $D_*$ denote the diameter of all external cells, including
all the derivative locations.

## 1. Differentiating the positive body

For a list $I$ of $k\ge1$ prescribed coarse left derivatives
write $\partial_I$ for their ordered product. For each block
$A$ of a partition of the positions keep its inherited order.
In the original measure, at each positive fiber,
$$
 \partial_I\log\mathcal Z
   =\sum_{\pi\ {\rm partitions\ of\ }I}
       (-\beta)^{|\pi|}\operatorname{cum}_c
                        \big((\partial_A S)_{A\in\pi}\big) .          \tag{1}
$$
Indeed a further outer derivative of a conditional cumulant
differentiates its entries separately and adds one entry
$-\beta\partial S$, by the log of its joint series with
commuting parameters. Start with
$\partial\log\mathcal Z=-\beta E_c\partial S$. This proves
(1), also on a repeated link with noncommuting axes.
Use [jets §4](overlap_hard_correlations_jets_dec24.md) for the
zero extension and differentiation. Trees (1),(5) give
$$
 \begin{aligned}
 \|\partial_I\log\mathcal Z\|_p&\le C_{k,p}\beta e^{-c_{k,p}D_*},\\
 \left\|\beta^{-1}\partial_I\log\mathcal Z-
        \sum_{\pi\ {\rm partitions\ of\ }I}
          (-1)^{|\pi|}T\big((\partial_A S)_{A\in\pi}\big)\right\|_p
       &\le C_{k,p}\beta^{-\epsilon/2}e^{-c_{k,p}D_*}.
 \end{aligned}                                                       \tag{2}
$$
Here $\epsilon=\kappa/2$ as in trees §1. These and the
bounds below use every finite $p\ge1$ in the coarse
marginal of the original body.

## 2. The gauge quadratic after integrating the hard links

For a coarse tangent $v$ write $J_C v$ for the derivative
of the fine plaquettes at $R_e$, under the coarse motion
with $X=0$, multiplied on the right by their initial
inverses as in the hard curl $B_C$. Use sphere coordinates
and the real transpose throughout. Write $B_{\rm coarse}v$
for the derivative of the coarse plaquettes in the same
right-translated frame. Define
$$
      P_C=J_C^*\big[1-B_C(K^0)_{\rm inv} B_C^*\big]J_C .
$$
On the prescribed array, with the matrix entries in
ordered coarse derivative directions $u,v$ at individual
links, we obtain
$$
 \boxed{\begin{aligned}
 \|-\beta^{-1}\partial_u\partial_v\log\mathcal Z-(P_C)_{uv}\|_p
      &\le C_p\beta^{-\epsilon/2}e^{-c_p d(u,v)},\\
 \tfrac9{4609} B_{\rm coarse}^*B_{\rm coarse}
           &\le P_C\le9 B_{\rm coarse}^*B_{\rm coarse}.
 \end{aligned}}                                                       \tag{3}
$$
The form inequalities are deterministic on **every**
coarse array. The first line is an averaged estimate.
It does not assert pointwise convexity of the coarse density.

For the first term of (1) divided by $-\beta$ use
$E_c\partial_u\partial_v S$. As for jets (2), the
coarse-coarse and hard-coarse Hessian entries differ
from $J_C^*J_C$ and $B_C^*J_C$ respectively by at most
$C_p\delta e^{-c_p d}$ in $L^p$. Each varying coarse
link affects a bounded number of reference links.
At small incident logarithms and coarse chords the
difference of the first variations from the reference
costs $C\delta$, and the ordered second variation in
the deficit carries $1-U_p$. Else use the exceptional
probability in masks (5). The log contributions have
the extra $1/\beta$ and jets §2 applies. Conditional
averaging is contractive. In the covariance term of (1)
use trees (4)–(5) and the hard-coarse comparison on both
sides of $(K^0)_{\rm inv}$. Exponential summation and
Hölder give the first line of (3). No symmetric averaging
of the ordered derivatives is required.

For the second line minimize $\|B_C Y+J_C v\|^2$ in the
hard tangent $Y$. This gives exactly $\langle v,P_C v\rangle$
by (1) of jets. The reference fine face is the identity
unless it crosses both coarse directions. On the doubly
crossing faces it is the coarse face in **nine** transverse
copies, so
$\|J_C v\|^2=9\|B_{\rm coarse}v\|^2$.
Write subscripts $0,1$ for restriction to all other faces
and to doubly crossing faces respectively. In jets §1
the bound $|Y|^2\le192\|(B_CY)_0\|^2$ used only faces
of the first list. Therefore
$$
 \begin{aligned}
 \|J_Cv\|&\le\|(B_CY+J_Cv)_1\|
                       +\sqrt{24\cdot192}\|(B_CY+J_Cv)_0\|,\\
 \|J_Cv\|^2&\le4609\|B_CY+J_Cv\|^2.
 \end{aligned}
$$
Minimization proves the lower bound, and $Y=0$ the upper.
In particular the comparison kernel has the same null space
as the coarse curl. At a nonflat array a gauge variation
can conjugate its face, so a zero curl is not inferred
from that variation.

## 3. The joint field logarithm in tree frames

Use $A_U$ of first lift (1) in the original $\chi,\eta$
coordinates, initially at fixed site frames. In the
exterior polynomial
$$
                         \mathcal W=\log E_c e^{A_U}
$$
first take the expectation over hard links at these
frames. For retained fields alone this gives the full
answer because they are insensitive to the nonroot
frames. Fine rows transported to their own cell roots
also have this property. For a list $L$ of $2r$ individual
coordinates, $r\ge1$, let $[\mathcal W]_L$ be its ordered
coefficient. Then, for every list $I$ of $k\ge0$ coarse
derivatives, including the empty list,
$$
 \boxed{\displaystyle
   \|\partial_I[\mathcal W]_L\|_p
             \le C_{k,r,p}\beta^{1-r}e^{-c_{k,r,p}D_*}.}            \tag{4}
$$
Indeed at fixed frames this coefficient is the sum over
pairings of the $2r$ positions of their exterior signs
times the cumulant of the $r$ entries of $B$. Place the
earlier coordinate first in each pair. This follows
from the commuting even monomials in the exponential.
The $r!$ possible orders cancel the Taylor factorial.
Applying the derivative rule of §1 gives a sum with
$q$ insertions of nonempty derivatives of $S$, factor
$(-\beta)^q$ and derivatives distributed among all
original entries and those $q$ blocks. Thus every
term has $r+q$ entries and costs the power in (4).
Trees (3),(5) give its leading coefficient explicitly:
keep the same signs, use $(-1)^q T$ on that list and
multiply by $\beta^{1-r}$. The error in (4) then has
the additional factor $\beta^{-\epsilon/2}$.
The estimates are uniform in the fixed site frames
by multilinearity in their bounded endpoint rotations.

In particular at degree four one gets, with the entry
notation using the given order of four external labels,
$$
 \begin{aligned}
 [\mathcal W]_{1234}
   &=\operatorname{Cov}_c(B_{12},B_{34})
       -\operatorname{Cov}_c(B_{13},B_{24})
       +\operatorname{Cov}_c(B_{14},B_{23}),\\
 \beta[\mathcal W]_{1234}
   &=T(B_{12},B_{34})-T(B_{13},B_{24})+T(B_{14},B_{23})
                           +\mathcal E,\qquad
 \|\mathcal E\|_p\le C_p\beta^{-\epsilon/2}e^{-c_pD_*}.
 \end{aligned}                                                       \tag{5}
$$
This separates two distant *pairs*, even if each pair
has coincident ends. It gives the actual uncontracted
coefficient of the retained logarithm.

## 4. Restoring the original site frames

For the original, untransported fine sources integrate
the site frames in $\exp\mathcal W$ and then take the
log. At degree $2r$ partition the coordinates into
even nonempty groups. Use the signed frame cumulant
of their $\mathcal W$ coefficients, with one term per
unordered partition. The sign is that of bringing
the coordinates into their groups in the inherited
orders. Even sizes make the group order immaterial.
The rule follows by the same exponential series.
A frame cumulant on more than one group vanishes
unless the groups are connected by **shared nonroot
fine sites**, by independence. This includes the
case where one group has no frame dependence and
the cumulant is zero. In a surviving term of $l$
groups with $2r_j$ coordinates in group $j$ the
bound, including $k$ coarse derivatives, is
$$
         C_{k,r,p}\,\beta^{l-r}e^{-c_{k,r,p}D_*}.                   \tag{6}
$$
Apply (4) to each group, Hölder to the conditional
coefficients and sum the diameters along the shared
locations. The derivative acts before or after the
frame integral with the same result. This supplies
the full joint coefficient, including terms of order
one from frames. An unrestricted $\beta^{1-r}$ claim
after the original fine frame integral would contradict
[the exact contact §5](../joint65_20261211/overlap_joint_covariance_20261212.md).

In (2)–(6) one external location fixed and the others
summed with a sufficiently small exponential in the
diameter cost only a fixed constant at each order.
These are estimates for coordinate coefficients.
Physical rows act by the original multilinear substitution
with their actual factors and transport. Estimates for
growing sums of those rows, or arbitrary functions of
the links depending on all sites, do not follow just
from a fixed-order coordinate estimate.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
