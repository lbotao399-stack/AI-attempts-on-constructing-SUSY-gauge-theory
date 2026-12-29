# A long-coordinate projection with a faster error

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/65f1dab44d68e0795e32594a45d3216d77240772).

Use [Space §§1–2](space.md), initially without items
2 and 3. This note improves the rate of the undifferentiated
part of [Transfer (2)](../overlap_e12_weak_graph_derivative_20261229/transfer.md).
The stronger rate is needed here because variation of
the first-step likelihood can cost $\exp(C_j y)$,
with $C_j$ itself depending on the incoming ratio.

## 1. A single subinterval

Fix one long coordinate. After expanding a term take
the private interval of Transfer §3 of length at least
$D_*=\lceil y^6\rceil$. The cuts there expose a product
$g$ used once in the selected coordinate. Its position
and orientation can depend on the term. Keep the
unselected links, conditional outputs, choices and
later variables as in
[Microscopic passage §1](../overlap_adjoint_20261205/overlap_microscopic_marks_passage_dec26.md).
Denote the complementary arguments by $D_0$, excluding
any recomputation from the selected links. The ket
retains its full dependence. Use
[Source (3)](../overlap_adjoint_20261205/overlap_coincident_marks_source_dec26.md)
with $H=\lceil y^4\rceil$ and the first row estimate for
up to $y^2$ groups. We claim
$$
 \left\|(g,D_0)_*\rho_{I,t}
           -dg\otimes(D_0)_*\rho_{I,t}\right\|_{\rm TV}
               \le C e^{-c y^{3/2}\log y}.                        \tag{1}
$$
This is an estimate with the single original normalization
and true complement. The proof needs the stated growing
group estimate. A bound only at each fixed number of
groups would not give (1).

Use the separated segments and eight reserve lists of
[Derivative passage §2](../overlap_e12_weak_graph_derivative_20261229/passage.md),
now with
$$
             b'=R=\lceil y^{3/2}\rceil
$$
segments and reserves per list respectively, meaning
$b'$ segments in total and eight lists each of $R$
reserve bonds. The extra pivot used for a derivative
in that proof is unnecessary here. Indeed $b'+8R<y^2$
eventually. The required length including the windows
excluded by Source §2 is bounded by
$$
       C((1+b'+8R)H+b'd_L M_{\rm seg})=O(y^{11/2})
$$
since $d_L M_{\rm seg}\le C'_j y\log y$ and the
fixed-ratio delays of Source apply. One can use
a fixed fraction of the private interval. A segment
still takes **one** group when invoking
[Microscopic passage (2)–(3)](../overlap_adjoint_20261205/overlap_microscopic_marks_passage_dec26.md).
No estimate on the simultaneous derivatives of all
its constituent bonds is taken. If other fixed
windows of radius $O(y^2)$ are specified avoid those
as well. Boundedly many additional exclusions of
radius $O(H)$ have the same length cost.

Write $U$ for the product of the eight success factors.
For the failed part use Microscopic passage (5). With
$S_N=\exp((\log\log y)^2)$ the error in variation for
the two measures has bound
$$
 C y^{C_I}\exp\{R\log C'_j-R S_N^{3/2}/2\}.
$$
Here $\log C'_j=o(S_N^{3/2})$ by the delays there and
$S_N^{3/2}/\log y\to\infty$. This is within (1).

For the successful part the trivial representation
of the difference vanishes. Each entry at representation
dimension $n\ge2$ has coefficient **measure** on $D_0$
of variation at most
$$
     C y^{C_I}\min\{y^{-b'/32},(C'_j R y/n)^8\}.                    \tag{2}
$$
This is the argument of Derivative passage (2).
The first bound uses only the segments with $U$
fixed, and the second uses the first successful
reserve in each list. In (2) the constant $C'_j$
in the second bound uses the delayed polynomial
costs of the good chart. The segment and reserve
estimates there use no bound growing exponentially
in the number of segments besides the displayed
decrease. The failed-list union already paid for
all event choices.

Peter–Weyl inversion costs at most $n^3$ for each
dimension, including the number of entries. With
$K=\lceil y^{b'/256}\rceil$ the sum divided by
$C y^{C_I}$ is bounded by
$$
        C\left(K^4 y^{-b'/32}+(C'_j R y)^8 K^{-4}\right).
$$
It is at most $C e^{-c y^{3/2}\log y}$.
Indeed $K^4\le16y^{b'/64}$ and $K^{-4}\le
y^{-b'/64}$, while $\log(C'_jRy)=O(\log y)$ here.
The absolutely converging series with measure
coefficients gives (1) on this part. Matrix
coefficients determine the image by testing on each
complementary Borel set. This proves (1).

## 2. Uniform finite degree

For coordinate $i$ let $P_i$ be the orthogonal
Haar projection onto the entries of all irreducible
representations up to a fixed dimension $n_0$ chosen
to include the degree $b$ adjoint polynomials of Space.
For example $n_0=2b+1$ suffices on SU(2), since
adjoint degree $b$ is contained in at most $2b$
fundamental tensor factors. Use the integral kernel
also on measures. Its operator norm in variation
is bounded by a fixed constant by the finite
sum formula. It acts on one graph coordinate only
and does not touch $A$ or the vector values.

Replace the single product by Haar in each term
as above. All other graph coordinates are in the
complement. Multiplication by the indicated adjoint
polynomials, actual contractions and passage from
$g$ to the coordinate $u g^{\pm1}v$ preserve
the finite span for the new density. The multiplier
remains *inside* the Haar integral. This gives a
measure fixed by $P_i$ on summing the replacements.
The errors for this coordinate stay within
$C e^{-c y^{3/2}\log y}$, since every fixed power of
$1/a$ costs only $e^{O(y)}$. Applying $1-P_i$ proves
$$
              \|(1-P_i)\mu_N\|_{\rm TV}
                         \le C e^{-c y^{3/2}\log y}.                \tag{3}
$$
Each coordinate is treated separately. No single
choice of intervals for the entire sum or common
success event for all the long coordinates is needed.

For item 2 of Space use [Kernels](kernels.md).
For item 3 take $T=\exp(\delta y^{3/2}\log y)$ with
a fixed sufficiently small $\delta>0$. The price of
the retained expansion in (1) is multiplied by at
most $T$. The lost part in (3) is bounded by
$C a^{-B}T^{-1/6}$, also in this rate with a
smaller constant in the exponent. Thus (3) holds
for the indicated full class. In particular the
joint coefficient against any product of matrix
entries with **at least one** long representation
above $n_0$ has variation in the short arguments and
$A$ bounded by (3), even when the other representation
dimensions are arbitrary. This last bound alone is
not summable over all representations.
