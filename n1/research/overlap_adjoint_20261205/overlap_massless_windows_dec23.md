# A conditional estimate on a growing physical neighborhood at zero mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14 and C18 at D01, D04 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [boxes (1)–(4)](overlap_massless_boxes_dec23.md) and
[separation (1)–(2)](overlap_massless_separation_dec23.md).
There is no restriction on $i\ge j$ or on $0\le m\le1$.

## 1. Marginals at the last division

Let $X_j$ here be the slab of [information §3](overlap_spatial_information_dec22.md)
starting at slice $j$ in any one direction, of length
$L=\lceil\beta\ell^2\rceil$. Include internal axial bonds and
transverse bonds on the interior slices. Its local exterior
consists of all other links with at least one endpoint at
cyclic axial distance at most $a^{-2}$ from the interval.
Call this set $B_j$. This includes all external links of
faces incident to $X_j$. Write $d_m(X_j;B_j)$ for the
relative entropy of the conditional of $X_j$ given $B_j$
to the pure conditional at the same $B_j$, averaged in
$\mathbb P_m$. Then
$$
       \boxed{\displaystyle
      d_m(X_j;B_j)\le C A\beta^{-1/8}\ell^{40}.}                      \tag{1}
$$
The transverse directions in $B_j$ extend over the full
period. The axial radius in physical units is $a^{-1}$.

If $N\le a^{-12}$ the ratio $\beta/\log N$ stays in a
compact positive interval. [Gauge (1)](overlap_thermal_rows_gauge_dec23.md)
at **2decb415dbfb49fcade8038dcfcde7b4dcac35b5** applies to
the full exterior. Its §1 uses only this comparability,
the grid $N=32\cdot3^i$ and $0\le m\le1$. Averaging out
the unused exterior decreases divergence by convexity,
since the pure reference depends only on incident faces.

For $N>a^{-12}$ take the largest power of two $M_0\le N/(8L)$.
Use starts $b+2Ll$ for $0\le l<M_0$ at any $b$.
At level $p$ group the intervals by $l$ modulo $2^p$,
and write $d_p=2^pL$. Stop at the **first** $p_*$ with
$d_{p_*}\ge a^{-2}$. This occurs before singleton groups
for sufficiently small $a$. At a split into the two child
unions $X,Y$ the separation is at least $d_p$, also across
the wrap since the starts lie in a quarter of the circle.
For any union $S$ write $d_m(S)$ with the full complement
as exterior. By the conditional product of the two pure
laws and the chain rule,
$$
       d_m(X)+d_m(Y)=d_m(X\cup Y)+I_m(X:Y\mid(X\cup Y)^c).           \tag{2}
$$
The joint conditional divergence on the right before
adding $I_m$ is the sum of both marginal divergences given
the common exterior plus one $I_m$. The left side includes
two such terms of information. This proves the identity.

For a final group $S$ and each of its slabs $X_j$,
$B_j\subset S^c$ since the spacing is at least $2a^{-2}$
between starts. The pure conditional on $S$ factors into
the single-slab kernels which depend only on the respective
$B_j$. At each fixed $S^c$ compare to this product, subtracting
the nonnegative divergence to the product of the **actual**
conditional marginals. Average, then use convexity for
conditioning on $B_j$. This gives
$$
 \begin{aligned}
 d_m(S)&\ge
 \sum_{\substack{j\\X_j\ {\rm in}\ S}}
 \mathbb E_m D_{\rm KL}\big(
        \mathbb P_m(X_j\mid S^c)\,\Vert\,\mathbb P_{\rm g}(X_j\mid B_j)\big)\\
 &\ge\sum_{\substack{j\\X_j\ {\rm in}\ S}}d_m(X_j;B_j).             \tag{3}
 \end{aligned}
$$
No other member of $S$ is conditioned on in either sum.
The same argument would not bound the sum of full exterior
divergences at this last step.

Divide the sum of (2) by $A M_0$ and use (3).
Translations restoring the spin seam make all the terms
$d_m(X_j;B_j)$ equal. The root costs at most $CVs$ before
division by boxes (4). The multiplier for level $p$ is
$2^p/(A M_0)\le16d_p/V$. Thus separation (2) gives
$$
 \begin{aligned}
 A^{-1}d_m(X_j;B_j)\le C\bigg[
 &Ls+a^{-2}(h+\log V)/V+
 \sum_{\substack{p<p_*\\{\rm levels}}}d_p e^{-c\omega d_p}\\
 &+\beta r\ell K/V+\ell\beta rK/V+
                            \beta^2 r(D_*+1)/V\bigg].
 \end{aligned}                                                       \tag{4}
$$
Indeed there are at most $C\beta$ levels, and at most
$C\ell$ with $d_p<\beta^{12}$. The sum of their distances
is below $2a^{-2}$. In (4), $a^{-2}h/V\le Ca(1+\log(1/a))$,
$\log V/V$ is decreasing for $V\ge a^{-48}$, and the
exponential series is smaller than $\beta^{-2}$ eventually
by $\omega L/\ell\to\infty$. Finally
$\beta r\ell K/V\le C\beta s^{3/4}\ell^3
=C\beta^{-1/8}\ell^{111/4}$ and
$(D_*+1)/V\le C(\ell/\beta^6+1/N)$. This proves (1).

## 2. Replacing a line with its ends and spectators retained

Suppose the reading uses only links in $X_j\cup B_j$.
Free the axial bonds of $X_j$ on transverse lines of
even coordinate sum. Write $Y$ for these bonds and condition
on $B_j$ and $X_j\setminus Y$ only. The conditional entropy
of $Y$ to the pure product of the individual bond laws,
in expectation, is at most (1) by the chain rule. Every
incident face has at most one free bond. In particular the
reference is a product over the $A/2$ free lines.

Select a distinguished straight path interval containing
the internal axial bonds of the slab on one transverse line.
Assume the reading uses those bonds just once, in their
product, and uses free bonds on at most $q$ lines altogether.
This is a deterministic restriction on the paths.
Use simultaneous transverse translations with the designated
line of even parity. In a common ordering of all free lines
the divergence on a selected marginal is bounded by the sum
of its individual full-order chain increments. Indeed one
averages out unused predecessors, decreasing each conditional
divergence to the same reference. Each line occurs in at
most a fraction $2q/A$ of the translates. The mean divergence
on the selected lines is at most $Cq\beta^{-1/8}\ell^{40}$.
All other arguments of the reading are among the conditioned
links. Translation preserves the original expectation on
translating the reading, including any fixed lift signs.
Pinsker's inequality and Cauchy–Schwarz bound the cost of
using the pure marginal on the selected lines, for readings
bounded by one, by $C\sqrt q\,\beta^{-1/16}\ell^{20}$.

The designated product now uses independent bonds conditional
on the held variables. The [good-bond test §2](overlap_thermal_rows_transverse_dec23.md)
is exterior measurable. A bad bond requires an incident
deficit exceeding a fixed constant. By boxes (4) the
probability that fewer than $L/4$ bonds are good is at most
$C/\beta$ using the expected number of bad bonds under the
original law. By [straight products (2)](overlap_straight_grid_dec22.md)
the whole cost of replacing the distinguished product by
probability Haar, leaving every other argument unchanged,
is bounded by
$$
        C\left(\sqrt q\,\beta^{-1/16}\ell^{20}
                  +\beta^{3/4}e^{-c(L/4-1)/\beta}+1/\beta\right).   \tag{5}
$$
Here, after the Haar replacement, return the other selected
lines to their initial marginal by the same entropy bound.
Equivalently center in the designated product before making
either replacement. Haar invariance absorbs its left and
right multipliers. For a single adjoint occurrence its Haar
mean is zero.

In particular, take $q$ bond-disjoint straight products $W$
of lengths at least $L+2$ and at most one period, within a
common box of axial spans at most $a^{-2}$ in fine units,
or on a torus of period at most $a^{-2}$. For product
probability Haar $dg$, telescope the centered readings in
each argument. Then
$$
 \boxed{\displaystyle
    \sup_{|F|\le1}\left|\mathbb E_m F(W)-\int F\,dg\right|
                    \le Cq^{3/2}\beta^{-1/16}\ell^{20}.}             \tag{6}
$$
Subdivide shared intervals before using (6), retaining the
same variable on repeated uses and its inverse on reversal.
For a fixed physical geometry, every positive subdivision
length exceeds $a(L+2)$ eventually.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
