# Conditional covariance in the unaugmented body

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15 and C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the balls (1)–(4)](overlap_neutral_decay_balls_dec24.md)
and [the component bound (2)](overlap_neutral_decay_freeze_dec24.md)
through **5bf93cd5e35add2e9e1ded8822a58a246331199e**.
Every outer $L^p$ norm in this note uses the original body
law of [target (2)](overlap_neutral_decay_target_dec24.md).
Here $p$ as a norm index is separate from the Pfaffian.
Write $d=d_b$, $x(e)$ for the cell of a hard link, and
$\operatorname{Cov}_c(F,G)=E_c(FG)-E_c F\, E_c G$.

For tests with the deterministic weights $L_F,L_G$ of
balls §2 and bounded values, for every fixed $1\le p<\infty$,
$$
 \boxed{\displaystyle
 \|\operatorname{Cov}_c(F,G)\|_p
    \le \frac{C_p b^{16}}{\beta}
       \sum_{\substack{X,Y\\\mathrm{cells}}}
             L_F(X)e^{-c_p d(X,Y)/b^8}L_G(Y).}                     \tag{1}
$$
It suffices for the weights to hold on all the completions
of almost every paired restriction. Data depending only on
the common coarse links may enter the tests. The constants
are independent of $N$ throughout (1) of the target,
including $m=0$ and all $i\ge j$.

## 1. Signs that can transmit a correlation

The following is the even expansion of
[the first-width calculation §2](overlap_hard_correlations_signs_dec24.md),
blob **a3bbd920c6a6d99378183b55c975b9913346cf6c**,
at the actual radii. Work conditional on the paired restriction.
The sign law is proportional to $e^{W(\sigma)}$, with $W$
invariant under simultaneous reversal. Start from all plus
and introduce the actual signs in order. In the increment
for sign $i$ introduce its predecessors from plus in order
of increasing distance of their sets from $I_i$, breaking
ties deterministically. Each change $w_{ij}$ at predecessor
$j$ is zero or a mixed difference of $W$ with some signs
fixed. It involves only $i$ and predecessors at distances
at most $d(I_i,I_j)$. Average the resulting identity with
its simultaneous reversal. The initial single-sign terms
become constants, and the new $w_{ij}$ are even under reversal
of their own lists and bounded by the first line of balls (4).

Subtracting the minimum on each list, write
$\exp(w_{ij}-\min w_{ij})=1+u_{ij}$. Conditional on the signs,
activate each list independently with probability
$u_{ij}/(1+u_{ij})$ at that assignment. Given the active
lists the sign law is proportional to the product of those
$u_{ij}$, and is invariant under reversal on each connected
component of the lists, including isolated signs. Using the
same uniforms, dominate the activations by independent
ones at probabilities $\min(1,2\|w_{ij}\|_\infty)$.
Let $r_i$ be the largest distance for such a dominating
activation centered at $i$, or zero if none. Conditional
on the restriction these radii are independent and
$$
  \Pr(r_i\ge l)\le C\beta b^{48}|I_i|e^{-c l/b^8}\qquad(l\ge1).
                                                                    \tag{2}
$$
Indeed at each $X\in I_i$ sum over all cells of distinct
predecessors at distance at least $l$, using at most
$C b^{32}$ for the exponential sum. Join two components
if their closed $r_i,r_j$ neighborhoods meet. This graph
contains the connections of the active lists.

For fixed cells $y,z$ write $\mathcal C(y,z)$ for the event
that both are frozen and their components are connected
in this graph, allowing the same component. On averaging
the paired data we obtain
$$
          \Pr(\mathcal C(y,z))
             \le C e^{-c R_0-c d(y,z)/b^8},
                    \qquad R_0=\lceil\beta^{1/32}\rceil .            \tag{3}
$$

Take a simple path of distinct components in the graph,
with first representative $y$ and the others chosen by
a fixed rule inside their components. Put $D_i$ equal to
the diameter of each component on this path. Its size is
at most $C(1+D_i)^4$. Consecutive representatives are at
distance at most $D_i+D_{i+1}+r_i+r_{i+1}$, and
$d(y,z)\le 2\sum_{i\ \mathrm{path}}(D_i+r_i)$.
For specified representatives and integer diameters use
freeze (2), then the conditional bound (2) for the radii
including the loose bound at zero. Formally apply the
conditional bound first at these components, then average
over the event in freeze (2). The choices of representatives
are counted by at most
$\prod_{i\ \mathrm{path}} C(1+D_i+r_i)^8$,
using the transition distances. No choices of ordering
labels of random components have to be counted.
Multiply the probability estimate by
$\exp(c' d(y,z)/b^8)$ for small $c'>0$. The remaining
sum per vertex is at most
$$
  \sum_{\substack{D\ge R_0,\ r\ge0\\
                             \mathrm{integer\ diameters\ and\ radii}}}
    C\beta b^{48}(1+D+r)^{12} e^{-cD/2-c r/(2 b^8)}
               \le C'\beta b^{152}e^{-c' R_0}
               \le e^{-c'' R_0}.
$$
All cell counts on a periodic torus obey the same polynomial
upper bounds. Summing over positive path lengths proves (3).

## 2. The two conditional histories

For the two histories $F,F'$ and $G,G'$ use
$$
  2\operatorname{Cov}_c(F,G)=E_{c,\mathrm{pair}}[(F-F')(G-G')].
$$
At fixed paired data and signs the right side inside the
average is the sum of the two single-history covariances
and $D_F(\sigma)D_G(\sigma)$, with
$D_F=M_F(\sigma)-M_F(-\sigma)$. The single-history terms
obey (1) directly by balls (3) and the two link counts.

For the last term introduce independent fair reversals of
the connected components of the **active** lists. Conditional
on these lists the reversals preserve the law and center
both differences by global oddness. Write
$$
    f(Y)=C b^{16}\sum_{X\ \mathrm{cells}}
                     L_F(X)e^{-c d(X,Y)/b^8}
$$
and define $g(Y)$ in the same way from $G$. By balls (4)
the change of $D_F$ on a reversal costs at most
$2\sum_{Y\in S_J\ \mathrm{cells}} f(Y)$ for the union $S_J$
of the frozen components with signs in this connected
component $J$. Expose the independent fair reversals
successively. Pairing the martingale increments at each
step bounds the conditional product average by
$$
     4\sum_{J\ \mathrm{connected\ components}}
          \left(\sum_{Y\in S_J\ \mathrm{cells}}f(Y)\right)
          \left(\sum_{Z\in S_J\ \mathrm{cells}}g(Z)\right).
$$
Only now replace connectivity by its dominating graph.
The latter need not preserve reversal symmetry. The norm
of each conditional connection probability costs at most
$\Pr(\mathcal C(Y,Z))^{1/p}$ by Jensen. Insert (3).
The two free sums in the convolution cost $C_p b^{64}$
after reserving $e^{-c_p d(X,X')/b^8}$ between the two
original arguments. Thus the sign term has prefactor at
most $C_p b^{96} e^{-c_p R_0}$, absorbed in (1).
No inverse moment was taken in passing to this $L^p$ bound.

In particular take each test to be a product of entries
of the actual retained matrix of
[changes (3)](overlap_neutral_decay_changes_dec24.md).
For lists of $r_1,r_2\ge1$ entries denote their combined
length by $r=r_1+r_2$ and the multiset of endpoint cells
of each list by $T_1,T_2$. Then
$$
 \boxed{\displaystyle
 \|\operatorname{Cov}_c(F,G)\|_p
   \le C_p C^r \frac{b^{20}}{\beta}
           \sum_{\substack{Y\in T_1,\ Z\in T_2\\\mathrm{ends}}}
                            e^{-c_p d(Y,Z)/b^8}.}                   \tag{4}
$$
Indeed each weight costs at most $C^{r_i} b^2$ times the sum
of the fixed-rate kernels from its ends. Sum these two
fixed-rate kernels in (1). All coefficients use the same
retained body and all rough components are integrated.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
