# Paying the action on a set of faces across different flag groups

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

## 1. The local moment

Work in [Marked §1](marked.md). Assign to each first mass site
$x$ a deterministic set $\mathcal B_x$ of positive bare faces.
There is no constraint on its shape. Suppose
$D_N=1+\max_x|\mathcal B_x|\le P_N$. Put
$$
  U_x=\sum_{\substack{p\in\mathcal B_x\\r_p\ge8t}} E_p,\quad
  Z_x=\exp((15/16)z U_x),\qquad H_j(x)=\mathbf1_{\{U_x\ge S_j\}} .
$$
Here $z$ is the fitted real Wilson coefficient of Marked §2 and
$S_j=j\,62\pi^2/81$. At any fixed $d\ge1$,
$$
 \boxed{\displaystyle
  \left[q^d\sum_{\mathbf e} Z_{x(e_1)} P(\mathbf e)\right]
                 \le P_N a^{-d}.}                                  \tag{1}
$$
In particular Marked (1), [Windows](windows.md) and
[Spectators](spectators.md) hold with this $H_j$ throughout.
Indeed use $H_j\le Z_x\exp(-(15/16)z S_j)$ and Marked (2).
The proof of the site identity in Windows (1) works for any
nonnegative site weights on the same field.

## 2. Representing the full tilt

Fix $x$ before transfer. Give each $p\in\mathcal B_x$ an
independent commuting variable $\zeta_p$ of square zero. On its
original owning flag group, only if $r_p\ge8t$, insert
$$
             1+\zeta_p\big(\exp((15/16)z E_p)-1\big).
$$
Multiply the factors for the distinct positive faces there.
Use an incident flag as the anchor for each such label. Keep all
original predicates and assignments when combining groups. The
coefficient vanishes unless the face is a failure and its
incident links are held as in Marked §2. Consequently only the
value of the factor is used in the exceptional estimate. All
orientations of the Wilson decomposition have already been
averaged in charging the face.

Use the sum over subsets of the $\zeta$ labels on the **final
answer** after taking the ordinary coefficient. This linear
functional on the square-zero algebra is not multiplicative.
By the original packing identity on each field every strong
face is supplied exactly once, so on that expression the sum
gives $Z_x$. The integrations and coefficient identities
preserve it. Intermediate products always kill repeated labels.

Take unit radii for these variables. For $m$ flags the number of
possible subsets of incident faces is at most $2^{24m}$. This
allows even a separate supremum of the coefficient for each
subset. For that supremum the absolute insertion costs at most
$\exp((15/16)z\sum E_p)$ on the chosen strong faces, which leaves
the same $1/32$ reserve as in Marked §2. The extra $2^{24m}$
is absorbed before the original packing sum by decreasing the
constant in its exponential per flag. By the hit estimate of
[Sites §2](../overlap_adjoint_20261205/overlap_division_sites_dec24.md)
each distinguished face thus costs at most
$C\exp(-c S_y^2)$ in the sum with a nonempty subset containing
it. The distinguished face already hits its assigned site.
This proof takes the sum over faces after the packing estimates.
It does not introduce a factor $2^{D_N}$ on a one-flag term.

## 3. Uniformity in the number of subsets

Call the fixed mass $X$. Use the order $X$, then the face
labels, then the globally summed masses for the root rule of
[Connected §1](../overlap_adjoint_20261205/overlap_division_connected_dec24.md).
For a fixed set of ordinary labels sum over face subsets at
unit radii in its norm (1). One can restrict this sum to
nonempty face subsets. Keep the empty subset separately.
For a block with $X$ there is only the parent of $x$ as root.
For a block with faces and without $X$ take the **sum over
roots** of the rooted norm, including for a new scalar. There
are at most $D_N$ such roots on each level, since one can fix
one of the vertices per face once and for all. Blocks with
neither $X$ nor faces keep the per-root norm of Marked (3).

Here are details of the estimate at unbounded face degree.
For pure face input let $u_{k+1}$ denote the sum over roots
at level $k+1$. On a linear step use
[Linear (1)](../overlap_adjoint_20261205/overlap_division_linear_dec24.md)
at each child root **before** summing it to its unique parent.
For the nonlinear sum use Connected (3) with the per-root norm
bounded by $u_{k+1}$ and count at most $D_N$ output roots.
Thus for the remaining increment, also allowing the newly
extracted scalar in the bound,
$$
   u_k\le L^{-2}u_{k+1}
          +D_N\frac{p_k u_{k+1}^2}{1-p_k u_{k+1}},\qquad p_k\le P_N.
                                                                    \tag{2}
$$
Here $L$ and the delay are as in Marked §3. A fixed initial
constant on the raw step can be allowed separately. The bare
sum is at most $C D_N e^{-c S_y^2}$ by §2. Hence for all large
$N$ the second term in (2) is at most $u_{k+1}/4$ throughout
and $u_k$ is uniformly smaller than every fixed inverse power
of $1+N$. The sum of the scalar costs over all levels is as
well. The $L^{-2}$ in (2) concerns a **linear** parent sum,
where each child is counted once. Multiplying a per-root
linear estimate by $D_N$ at every step would not give (2).

For the other inputs retain exactly the weights of Marked (3)
with the flag row now denoting nonempty face support without
$X$. Use the last row there for $X$ with any face subset.
These weights multiply under disjoint ordinary partitions.
Linear terms have the same ratios as in Marked, by summing
the prescribed-root estimate in the face row. In a nonlinear
term let $l\ge1$ be the number of children with any ordinary
labels and $m$ the number of pure face children. At fixed
ordinary degree there are boundedly many ordered ordinary
partitions. In Connected (3) the interlacings with pure
children cost at most $\binom{l+m}{l}$. The resulting sum
$$
    D_N\sum_{m\ge0,\ l+m\ge2}
          \binom{l+m}{l}\,p_k^{l+m-1} u_{k+1}^m
$$
is at most a polynomial for $l\ge2$ and at most $P_N u_{k+1}$
for $l=1$. This includes the possible output root count.
Use the sum of the empty and nonempty bounds when the faces
in a child are unrestricted. If $l=1$ the coefficient with
no faces in that child is already bounded by Marked with no
flag. Thus after division by the weights the only repeated
extra multiplier at the same ordinary degree is at most
$1+P_N u_{k+1}$. Its product stays bounded. Proper ordinary
partitions use lower ordinary degrees, so summing over the
at most $N$ levels proves the stated polynomial bounds by
induction. Small radii for the finitely many ordinary labels
can be imposed and divided out as in Marked. The infinite
geometric sums here majorize finite face expansions uniformly.

Pure face scalars exponentiate at bounded cost. On the fixed
output the remaining pure face entries have bounded total
norm as well. Their regular exponential and the packing sum
are bounded by exponentiating that norm as in Sites §3.
The unmarked normalization and the positions of the ordinary
letters are unchanged. Every other scalar uses at least two
ordinary labels by charge. For the surviving ordinary factors
and extracted scalars use Marked §4, with no volume factor
for the face row, which was summed over roots already. Sum
the first site $x$ once. This proves (1).

## 4. Larger balls and different centers

In [Cores §1](cores.md) replace $R\le b_N/100$ by
$$
                         tR^2\longrightarrow0.                     \tag{3}
$$
All its estimates through (2) still hold. In particular the
discarded term costs $O(t)$ and the other local chords cost
$O(t^2 R^4)$ in squared norm. This includes $R=y^\gamma$ for
any fixed $0<\gamma<1/4$. For $x\in B_R(z_1)$ choose all faces
meeting $B_{6R+2}(x)$ in $\mathcal B_x$. Use a deterministic
upper bound on $R$ here. The sum covers the required strong
faces even if they belong to many groups. Its cardinal is
polynomial in $1+N$, so §1 applies.

More generally take opposite chiralities satisfying Cores §1
with (3) at respective centers $z_1,z_2$, even with different
radii $R_1,R_2$. Suppose the center distance has a deterministic
polynomial bound $M_N$. Take $\mathcal B_x$ to be all faces
meeting the ball of radius $M_N+6\max(R_1,R_2)+2$ about $x$,
again using deterministic upper bounds. For every
$x\in B_{R_1}(z_1)$ both applications of
[Threshold (1)–(2)](threshold.md) may use the **same** set
of strong faces of $\mathcal B_x$. Indeed the discarded bound
for each vector only improves on enlargement, and on a
bounded-action subsequence each local strong sum is bounded.
The weighted two-norm argument for either vector needs only
its own local ball. Apply the Hodge projections after taking
this common set. Orthogonality gives the joint lower bound
$128\pi^2/81$ even on overlapping balls. This avoids adding
two lower bounds on possibly overlapping energy sums.

As in Cores §2 the conclusion is uniform under common rates.
For the six-slot test only the first vector has to come from
the participating heights. This argument gives no joint
price for centers separated by a fixed physical distance.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
