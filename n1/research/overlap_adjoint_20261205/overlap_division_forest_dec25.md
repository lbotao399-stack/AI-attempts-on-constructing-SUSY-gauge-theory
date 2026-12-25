# Exact contact transport on the observed ternary forest

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Input [combined (1)–(5)](overlap_division_combined_dec25.md)
through **fe3276e73eb3e0e5959661f89de97661d2a591f3**.
Use [the actual gauge map and hierarchical rows](uv20_exact_blocking.md),
blob **f1c9be16f985bef85869c7c86f04981537aa3ca4**.
All paths in this note use those very rows, with
arbitrary allowed deterministic data. The absolute
error in combined (5) allows other fine paths too.
For the **leading** term the path choice matters.

## 1. Gauge averaging with repeated and reversed transports

Work in the common fundamental cells with their
original seam convention. Let $\Lambda_k$ be
the fine sites divisible by $3^k$ in all four
coordinates, $0\le k\le J$. In each block from
$\Lambda_k$ to $\Lambda_{k+1}$ connect each
nonroot site $v$ to its parent $p(v)$ by the
prescribed transporter $O_v$, directed to the
parent. This is a signed adjoint matrix. It
uses links of width $3^k$, hence ordered
products of the original links. Omit the
identity for the zero offset. View the whole
transporter as **one edge on its endpoints**,
even where intermediate paths share links.
Every site outside $\Lambda_J$ occurs in
exactly one difference
$\Lambda_k\setminus\Lambda_{k+1}$. Its parent
belongs to $\Lambda_{k+1}$ and so has strictly
larger last membership level. There is one
outgoing edge per nonroot and none at the
final roots. This finite graph is a forest.
It does not say that the union of the
microscopic paths has no circuits.

At a fixed microscopic argument, under
site rotations with adjoint matrices $R_v$,
$$
            O_v\ \longmapsto\ R_{p(v)} O_v R_v^T .                  \tag{1}
$$
Every intermediate rotation cancels even
between two actually shared coarse bonds.
The product of these edges on the unique
chain to a width-$3^k$ ancestor is the
transport of the corresponding summand
of $Q_{3^k}$. This is just the order of
the successive actual means. Hence $M,N$
and $Z_{\rm c}$ in [joint (2)](overlap_division_joint_dec24.md)
are polynomials on this one forest, by
expanding their fine scalar products.
In those fundamental cells the edges do
not cross the thermal seam. In a translated
spin frame keep the fixed transition signs
in these polynomials.

Give all $R_v$ off $\Lambda_k$ independent
adjoint Haar law, with $R_v=1$ on $\Lambda_k$.
Then the edges below level $k$ in (1) have
independent Haar law up to the fixed signs,
and all other edges are unchanged. Indeed
integrate the independent rotations in leaf
order. A leaf rotation enters just one edge
and Haar invariance removes both its original
matrix and its parent rotation from that
integral. Repeat until reaching $\Lambda_k$.
This proves the **joint** assertion by applying
the argument to any bounded function of
all the transformed edges. Each occurrence
of a given edge always uses its same draw,
with transpose for reversal. This includes
a large-scale path containing a whole
path of a smaller-scale row.

Write $H_k$ for the polynomial obtained from
$Z_{\rm c}$ by this averaging. In particular
$H_0=Z_{\rm c}$ and $H_J$ is independent of
all links. Also $H_k$ is a function of the
actual retained gauge products at level $k$:
the remaining edges are made of just those
products. These polynomials are consistent
under further such averaging. At any fixed
choice of the original links, the absolute
coefficient sum of $Z_{\rm c}$ averaged
over all the rotations, with elementary
radii of sum at most $R$ in each kind, is
bounded by
$$
     A_R=1+\sum_{\substack{l\ge1\\\mathrm{elementary\ degrees}}}
             \frac{(2R)^l}{l!}(C\sqrt{1+l})^l<\infty .             \tag{2}
$$
Use joint (4),(6), or its proof without
the fine contact. Integration over the
final roots does not change the full
forest average. The same absolute bound
after full rotations applies to $H_k$ by
Jensen's inequality and consistency.
This argument does not require a pointwise
bound independent of the number of widths
on fixed aligned link arrays.

## 2. The leading measure at each depth

Let $\sigma$ be any finite complex measure
on the original links invariant under site
gauge transformations. For each $k$ let
$\sigma_k$ denote its image under the
actual gauge map of depth $k$, with
$\sigma_0=\sigma$. Then
$$
   \boxed{\displaystyle
       (Z_{\rm c}\,\sigma)_k=H_k\,\sigma_k,\qquad
       \sum_{\substack{I\\\mathrm{label\ sets}}}
           r_I\,\|[H_k]_I\,\sigma_k\|_{\rm TV}
                                \le A_R\|\sigma_k\|_{\rm TV}.}       \tag{3}
$$
Here the subscript on the parenthesis means
image, and $\|\cdot\|_{\rm TV}$ is the total
mass of the variation measure. To prove the
first identity test with any bounded retained
function. Rotations off $\Lambda_k$ fix its
arguments exactly, since each retained link
is an ordered product between sites of
$\Lambda_k$. Insert the independent average
in (1) by invariance of $\sigma$. This leaves
$H_k$ inside the image integral. For the
second assertion $\sigma_k$ is invariant
under all remaining site rotations by
equivariance and surjectivity of the
restriction of rotations. Its variation
measure has the same invariance, by the
partition definition of total variation.
Apply (2) at those links. This proves (3)
even when $\sigma$ or $\sigma_k$ charges
a set of zero vacuum probability. In
particular the fully integrated coefficient
is $H_J$ times $\sigma(1)$, where $\sigma(1)$
denotes total signed mass.

The application is a family of gauge-invariant
linear evaluations of the retained ket at $s$
in combined (1). In the presence of fields
and tags at several levels require the
evaluation to be invariant after the induced
rotation of the whole history. For a label
set $D$ of these additional sources let
$\sigma^D$ be the image on the original
links of this evaluation of $v_s^{\rm hist}$
times $d\mu/\mathcal Z$. Its invariance
follows by changing the remaining frames
and links in the integral, without any
conditional division. Let $\nu^D$ use
$\mathcal Y_s$ in place of $v_s^{\rm hist}$
on those same draws, with elementary
coefficients first. If the sum of operator
norms at the additional radii $r_D$ is at
most the multiplier of combined (5), then
$$
 \begin{aligned}
       \nu_k^D&=H_k\,\sigma_k^D+\mathcal E_k^D,\\
       \sup_{0\le k\le J}
       \sum_{\substack{D,I\\\mathrm{additional,\ elementary\ sets}}}
            r_D r_I\,\|[\mathcal E_k^D]_I\|_{\rm TV}
                    &\le C_R a^\varepsilon .                        \tag{4}
 \end{aligned}
$$
One may even sum the errors in (4) over
all $k$: the extra factor $1+J$ is at most
$C(1+x_N+\log(1+d))$. Under (2) of combined,
increasing the onset and taking a smaller
exponent if necessary, the total error is
at most $C_R a^{\varepsilon/2}$. Indeed
$\log(1+d)\le C N$ there and
$(1+N)L^{-N\varepsilon/2}$ is bounded.
The errors are summable in $N$ as well.
This is a joint statement about the full
measures, including their singular parts.
For the leading term the estimate is a
multiple of the **actual current measure**
at that depth. Only for the final integral
does the exact factorization use its signed
mass alone.

## 3. A mixed test with a shared birth

On $\xi_p\eta_q\eta_r\eta_t$ in that order,
the entry of $H_k$ is the average from
§1 of the **single** polynomial
$$
                  M_{pq}N_{rt}-M_{pr}N_{qt}+M_{pt}N_{qr}.          \tag{5}
$$
For example a row at width $h$ on $r$ and
one at $h'$ on $t$ have multiplier
$a(\min(h,h')-1)/2$ on their fine pairing.
Keep this multiplier also when $r,t$ use
the same root as $p,q$. Taking $D$ to be
two corrected odd insertions in (4) multiplies
that average by the measure of their full
coefficient, including its quadratic and
scalar corrections. The difference contains
the fine contact on the two ordinary slots
left by the equation pair and the two
centered ordinary insertions on the retained
ket. Both are included in combined (5).
When passing to a different exterior order,
use the permutation of all source variables,
including the two odd insertions. No two
independent averages of $M$ and $N$ would
give (5) in general.

This calculation is for the joint centered
prescription of combined (4). It specifies
the leading factor for the actual noisy
hierarchy. A second, nonnested choice of
paths in a leading contact can create a
loop even on the endpoint graph. In that
case (1) does not give an independent
Haar integral on all its edges. Nor does
(3) bound the variation of a general
renormalized current measure by its
signed mass.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
