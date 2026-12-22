# Stability of the two exterior responses under repeated joins

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **44e04c2ee99f8c798e454329263b8c7051470a5d**.

Use [the tests and the estimates (1)–(7)](overlap_doubling_ends_dec22.md)
at **c3a6706f56594e4619b30a751d0ffb68061c1453**. Take any fixed
integer level $l\ge1$ and equal length $k$ or $k+1$ for all leaves
in a tree. Join pairs in the actual time order with crossing
links set to identity and positive factors at their shared split.
Use at most $q\le\beta^3$ leaves and depth at most
$r=\lceil\log_2 q\rceil$. At each internal node require
$$
              \log J(X,Y)\ge-C_2 l H                                \tag{1}
$$
with a fixed constant $C_2$, where $J$ is the single-join ratio
at zero mass in [single join (2)](overlap_doubling_join_dec22.md).
Use the reflected coordinates there for the two children at the
shared end. This is an actual restriction on the new integral.
It is not assumed of the original thermal field.

We prove (6) of the end estimates at zero mass for **every node**
with common constants independent of depth and $l$. At a node the
two tests of §2 there are inherited from the two outside leaves.
We also prove that in the first line of (6) one may use
$C l A\tau^3$ in the unweighted bound. No resampling of a
middle with a known thermal law is involved.

## 1. The logarithmic price of a small singular value

Suppose the children satisfy the unweighted comparison with
right side $l H_0$ and the inherited end tests. The symbol
part of (6) is automatic. The weighted trace is not used in
end estimates (7). Write $F$ for the four-interval relative
operator of the joined double. By (1), single join (1)–(2)
and end estimates (7),
$$
 \log|\det F|=4\log J\ge-4 C_2 l H,\qquad
 \sum_{j\ {\rm slots}}\log^+\sigma_j(F)
            \le\tfrac12\|F^\dagger F-1\|_1\le C l H.
$$
Hence the sum of positive inverse logs is at most $C l H$.
The interior $G$ of single join (3) now satisfies
$$
          \#\{\sigma(G^{-1})> C e^s\}\le C l H/s,\qquad s\ge1       \tag{2}
$$
by (4) there. Paying for the inverse with just the separate
trace norms of the two children would give $C l A/s$ here.

## 2. The same exceptional output directions

At a given exterior end track the **whole row** of
$W_X-W^{(d)}_{X,m}$ from both inputs, with $W_X$ at zero.
Track also whole columns with that output and input interchanged.
At height $j$ above the leaves, for
$$
 s=h/[8(r+1)],\qquad h_j=h-2js ,
$$
each is the sum of a matrix of rank at most
$l A\tau^3+C_3 j l H/s$ and a matrix of trace norm at most
$l A\tau^3 e^{-h_j}$. In particular $s\ge1$ eventually.
Indeed at $j=0$ take the singular split in end estimates (1).
Both orientations give the same bounds, since reversal takes
$W$ to a unitarily transported negative adjoint.

For the step let $U$ extract the outside ends of the two
children, $P$ select the inside ends, and use the ordered
[response formula (5)](overlap_length_boundary_dec22.md)
on their concatenation $I$:
$$
 W_I=R\mathcal W R^\dagger-
      R\mathcal W P G^{-1} L_1 P\mathcal W R^\dagger,\qquad
 R=U+B_1 P,\quad \|B_1\|\le C e^{-c' k}.
$$
Here $\mathcal W$ is the direct sum of the child responses.
The distance from the join to either end on the reflected
double is at least $k-1$. Replace $G^{-1}$ by the retained
part in (2), costing $C l H/s$ in rank. Replacing $R$ by
$U$ on both sides then costs $C l A e^{s-c'k}$ in trace
norm, since the children's trace bounds are $C l A$ by
the unweighted comparison and the end tests. In the remaining
expression the exterior row after subtracting its target row is
the old child error row composed on the right by
$$
            U^\dagger-P(G^{-1})_{\rm retained} L_1 P\mathcal W U ,
$$
with the child included in the direct sum. Indeed the target
has zero exterior-to-interior block. This composition has norm
at most $C e^s$. In particular an old exceptional row has its
**same output subspace** in the two terms. It costs its rank
once. For the column use on the left
$U-U\mathcal W P(G^{-1})_{\rm retained} L_1 P$.
The two trace errors fit the next-height allowance since
$C e^s\le e^{2s}/2$ eventually and $k/h\to\infty$.
This proves the induction, taking the larger child height
when they differ.

For clarity the unweighted hypothesis in §1 closes throughout:
$$
    r H/s\le C A\,\ell^4/(\beta\tau d)=o(A\tau^3),
            \qquad A\tau^3=o(H_0).
$$
Add the two exterior row estimates and use norm at most two
of the whole response difference to bound its trace norm by
twice the removed rank plus the retained trace norm. For fixed
$C_2$ take $C_3$ from (2) under the bound $l H_0$, then $N$
large enough for the displayed absorptions. There is no iteration
of an unspecified multiplicative constant on the ranks.

## 3. A common frequency weight

We supply the weighted part of (6) separately. Use the direct
sum of all leaves of a node at zero. For dyadic $b\ge2$, split
each leaf as in end estimates (2) when possible, keeping it
whole otherwise. Denote these pieces by $I$ and the node by
$Y$. By the determinant part of [frequency trim §1](overlap_frequency_trim_dec20.md),
the sum of positive inverse singular logs of the join on these
pieces is bounded by
$$
 C\sum_{I\ {\rm pieces}}\|W_I\|_1+
           \log\frac{\prod_{I\ {\rm pieces}}|\det b_I|}{|\det b_Y|}
                 \le C q l A(1+\log b)^2 .                          \tag{3}
$$
Indeed the log ratios telescope through the leaves and the
internal nodes. Each internal contribution is $-2\log J$ by
the physical normalization, bounded above by (1). All leaf
trace sums and split losses use (1)–(2) of the end estimates.

Here the bounded joining factors in frequency trim (2)–(3)
hold on an arbitrary number of pieces with a common bound:
use the two doubled stencils and the compressed resolvent
identity of [comparison of ends §1](overlap_frequency_ends_dec20.md).
Every changed hop is at a piece end, and their total difference
has operator norm at most 14 by the direct sum and full stencil
bounds. The joint end inclusion on both copies is isometric.
The same resolvent products give $L_1$ bounded independently of
the number of cuts. For $T_Y^\dagger=R\mathcal T^\dagger$ the
columns on pieces at distance at least $b$ from both outer ends
are jointly bounded by $C e^{-c'b}$: in the resolvent difference
only stencil changes incident to those pieces feed their columns,
and one uses exponential conjugation from the two outside slices.
The same conclusion with distance $b-1$ suffices here.

If $b\le N$, all pieces of length greater than $2b+1$ are
at this distance. In the others use the deterministic rank
$C A/b$ and retained norm $e^{C b^4}$ per piece of frequency
trim (4). Remove rank $C q l A(1+\log b)^2/b$ from the inverse
in (3), leaving norm at most $e^{\epsilon b}$ for small fixed
$\epsilon$. For $j=\lceil C_4 b^4\rceil$ apply trim (5) to the
short pieces and use the joint distance estimate on the others.
As in trim §3 the remaining trace cost is at most
$C q l A(1+\log b)^2 e^{-c''b}$. By contractivity and interlacing,
$$
        \|(1-P_j)W_Y\|_1\le C q l A(1+\log b)^2/b .                 \tag{4}
$$
For $b>N$ all leaves are left whole. In this range the deterministic
bound of trim (4) still applies with **depth $N$** to each leaf,
but its rank alone would not sum. We instead impose additionally
on each leaf the test
$$
                 S_X\le l |X|(1+\log N) .
$$
This can be included in the least level of the end estimates by
translated tests (2), in both orientations. It has no role in
the mass comparison. If $C(|X|+S_X)\le C_5 b^4$, keep the full
inverse of that leaf by [link (3)](overlap_cut_observation_dec19.md).
Otherwise remove its entire rank. This costs at most
$C A |X|(|X|+S_X)/b^4\le C l A/b$ since $|X|\le N$ and
$b>N$. Thus (4) holds also for this range after fixing $C_4$.

Between successive frequency cutoffs in (4) the weight costs
$C b^{1/2}$. Summing over dyadic $b$ and using the unweighted
trace at the bottom gives
$\|\Lambda W_Y\|_1\le C q l A\le C l A\beta^{10}$.
The same bound holds in the reversed coordinates. This completes
the estimate at any node satisfying (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
