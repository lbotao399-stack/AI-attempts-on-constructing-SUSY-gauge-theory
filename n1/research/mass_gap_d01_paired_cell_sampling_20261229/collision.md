# Paying for every short mutual pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2, XuGap U08–U09.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/05db131ed28ed136e584dfea0909fba9e9954572).

## 1. The physical positive sums

Use [Tilt](tilt.md). For each lattice site $x$ choose
a deterministic set $\mathcal B_x$ of bare positive faces
within a distance $P_N$ of $x$ **in lattice units**.
Include the empty set as a possibility. Write
$$
   U_x=\sum_{\substack{p\in\mathcal B_x\\ r_p\ge8\tau}}E_p,\qquad
   S_j=j\,62\pi^2/81,\qquad
   H_j=\{x:U_x\ge S_j\}.
$$
Thus $H_0$ is the entire lattice and $H_j$ decrease.
Take $m\le M$ physical ordinary complete lines, each with
both factors $\sqrt q$. Partition their indices into
nonempty blocks of sizes $k_B$. Use separation
$0<\rho\le1$, $\rho^{-1}\le C_*$, **between** blocks.
Within a block there is no required separation. Define
$$
                  J=\sum_B\lfloor k_B/2\rfloor
$$
locally in this note, independently of the plateau index.
Require that in each block of size at least two some one
of its indices has site in $H_{\lfloor k_B/2\rfloor}$.
Let $C_I$ denote the sum of
$$
                q^m P(I,\mathbf e)
$$
over all allowed physical lists including the signs, with
$I=\varnothing$ or the one actual complete mark $f$ as
in [Packets](packets.md), with no projected output.
All conditions on the labels refer to the ordinary list.
The mark itself is excluded from the blocks.

If $J\ge1$, we claim
$$
 \boxed{\qquad
       [C_I]\le C_*\,a^{J/8-2\epsilon(M+1)}
                    \le C_* a^{1/16}.
       \qquad}                                                      \tag{1}
$$
This estimates the positive complete sources directly
at any fixed degree. It works in the presence of
arbitrary singular kernels. If $J=0$ use the bound
$\rho^{-2m} B_I$ of Packets directly, including its
better measured estimate.

## 2. Retain a distance factor for the optional mark

For the uncut row $f$, use the growth estimate
[Hardy (3)](../overlap_d01_actual_Hardy_packets108_115_dec29/d01-actual-T-prefix-suffix-multiscale-Hardy-no-exp-full-depth-loss-dec29.md)
with log exponent zero. With the other labels fixed,
$d_f$ denotes the distance from a new site to the
nearest of the $m$ ordinary sites clamped to $[a,1]$
(or one if there are none). Then on each field
$$
          P(f,\mathbf e)\le P_N q
                      \sum_{e_f}d_f^2 P(\mathbf e,e_f).              \tag{2}
$$
Indeed as a function of the first complex row of one
complete line with its spin partner, the coefficient
is a nonnegative Hermitian quadratic form by Square.
Apply weighted Cauchy–Schwarz to its positive square
root in the physical complex basis. The reciprocal
weight sum against $|f|^2/q$ is at most polynomial
by summing Hardy over the fixed list of centers,
using the counting bound when the list is empty.
A spin partner used first gives the same complete
line with the paired orientation, so the complex
basis introduces at most a factor two. No mark on a
single sharp projection occurs in this argument.

## 3. Fix witnesses before integrating

Take a union bound over the index chosen in each
nonsingleton block. At fixed ordinary sites their
face sets are disjoint for sufficiently large $N$,
since $aP_N=o(\rho)$. Use their union for $D_0$
in Tilt (1). By
[Weights §1](../overlap_adjoint_20261205/overlap_deletion_product_dec28.md)
and [Interval (1)](../overlap_adjoint_20261205/overlap_window_interval_dec28.md)
one has $z/\log(1/a)\to3/\pi^2$. Thus
$$
   (15/16)z S_1/\log(1/a)\to155/72>17/8 .
$$
The product of the required indicators is bounded by
$a^{17J/8} Z_{D_0}$. There is no sum over an
independent witness site here. We need a label on the
physical positive side that actually sees the witness.

Now take $n=m$ or $n=m+1$ according to (2). The
bracket of this term is at most
$$
             P_N a^{17J/8-2\epsilon n}
                \sum_{\mathbf x} a^{4n}
                       \prod_{i=1}^n d_i^{-\alpha_i},               \tag{3}
$$
with the inter-block separations, $\alpha_i=3-2\epsilon$
at ordinary sites and $\alpha_f=1-2\epsilon$ at the
possible appended site. Each $d_i$ takes the minimum
over all other sites **including** that appended site.
The clamp applies even at identical positions.
Extra restrictions on the original lists, for example a
spectral event or other adaptive choices, can be dropped
by positivity first.

## 4. Sum (3)

On each tuple with $n\ge2$ draw one outgoing arrow
per vertex to a minimizing neighbor, breaking ties by
smallest index. The only directed cycles have length
two. Indeed the distances along any cycle are
nonincreasing and hence all equal. For a cycle of
length greater than two, the predecessor of the
smallest index and the successor of that index
would both point to it. With the convention that each
vertex has exactly one outgoing edge this is impossible
on that cycle.

Split by the finitely many graphs. Delete arrows of
clamped length at least $\rho$, paying at most
$\rho^{-3n}$ in total. Drop all restrictions after
the deletion for the summation. The surviving mutual
pairs are disjoint. Any consisting of two ordinary
vertices lies in the same block, hence at most $J$
such pairs occur. At most one pair can involve the
extra vertex $f$.

Sum noncyclic leaves first. On the four-dimensional
torus at fixed period, for any center and $d'$ the
clamped distance to it, shell counting gives
$$
       a^4\sum_x (d')^{-b}\le
           \begin{cases}
               C_b & 0\le b<4,\\
               C a^{-2} & b\le6,\ b\ge4.
           \end{cases}
$$
Indeed a ball of radius $r\ge a$ contains at most
$C(r/a)^4$ sites up to the fixed cap, and the last
case follows by increasing $b$ to six. Each leaf
has exponent less than four. For a mutual pair sum
one vertex with **both** exponents. At ordinary pairs
this costs at most $C a^{-2}$. At a pair involving
$f$ the exponent is $4-4\epsilon<4$ by the factor
kept in (2). Sum remaining free roots with $a^4$
per vertex, including isolated ones. The same bound
holds for $n=0,1$. Thus the sum in (3) is at most
$C_* a^{-2J}$, proving (1). In particular the
position price of an arbitrarily large block is
controlled by its number of disjoint mutual pairs,
including partial diagonals of all orders.

## 5. A witness independent of the list

Without any restrictions on the $m$ ordinary lines,
the same proof, now summing an additional free witness
site, gives for every fixed positive integer $j$
$$
 \left[\mathbf1_{\{H_j\ne\varnothing\}}
         q^m\sum_{\mathbf e} P(I,\mathbf e)\right]
 \le P_N a^{17j/8-4-2\lfloor m/2\rfloor-2\epsilon(M+1)} .           \tag{4}
$$
Here the extra witness has no mass, yielding a cost
$O(a^{-4})$. It is outside the graph. This estimate
also applies to the empty list and to either sign of
the uncut mark. Its usefulness for high layers will
come from controlling both sides of a **square**
on this same event.
