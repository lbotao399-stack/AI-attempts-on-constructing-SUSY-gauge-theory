# Endpoint count with fixed and moving Wilson transports

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana E08
at E07, E15 and E16. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC.
Work on [the signed sequence](wilson_repeated_target_dec23.md).
The issue in counting several one-hit breakings is that
a free position along an already chosen path can cost
$a^{-1}$ even up to polynomial factors in $\beta$.

## 1. Isolated endpoints

Use the fixed-order entries of [polynomial §§2–4](wilson_current_products_polynomial_dec23.md)
after the replacement there. Allow boundedly many time-last
adjoint transports, including fixed paths of the same kind.
The local factors consist of the stated polynomial contractions,
boundedly many shifted link polynomials of fixed radius, and
scalar position masks bounded by a power of $\beta$. Put
$P=\lceil\beta^6\rceil$ and use fine lattice maximum distance
in the common lift. A single transported adjoint ending farther
than $100P$ from all grid vertices and from **every other
transport endpoint** gives a reading bounded at fixed positions by
$$
             \mathcal A_s(H)\ \le\ C e^{-c\beta^2} .                \tag{1}
$$
The fixed transports count among the other endpoints. The
bound allows the indicated endpoint to lie in the interior of
another path. It applies to one occurrence of an adjoint,
before contracting its color with any nearby local coefficient.

First sum the high and exterior terminal labels by polynomial
§3. Its exponential bound with $b/\beta$ in the exponent
is smaller than the right side of (1). At the remaining bounded
labels only finitely many cells are involved. In each cell
the order $x,y,z$, then time gives a rooted tree of the carrier
paths, including any prefix. The positive grid edges are
additional axis paths in this tree with their far ends as leaves
before identifying the grid vertices. Each positive bond lies
in the tree of at most one cell by its initial point.

Let $r$ be the depth of the given endpoint, the sum of its
cell coordinates. It exceeds $100P$. In the depth band
$[r-10P,r-8P]$ choose an incoming straight interval on its path.
Split at all path turns, forks and ends. Excise all local
neighborhoods of radii $2L+O(1)$ with $L=\lceil\beta^{7/2}\rceil$.
The number of splits is bounded at fixed order and the total
length excised on a straight run is $O(L+1)$. Take a remaining
interval of length at least $c_1P$. Each carrier uses the whole
interval or none of it. Any other path using it continues
through depth $r+8P$, since an earlier endpoint, including a
grid leaf, would be within $10P+18P$ of the specified site.

Take the continuing paths in the band $[r+4P,r+8P]$.
Choose a common depth interval in this band excluding the
turns, forks and local neighborhoods on **all** those paths.
Again there is one of length at least $c_2P$. The distinct
resulting outgoing segments are bond-disjoint and straight.
Each path using one must also have used the incoming segment
by uniqueness of its prefix. Every continuing path uses
exactly one outgoing segment. The specified path uses none.
When there is no continuing path omit this second operation.

On these disjoint segments apply [strips (2)–(3)](wilson_cell_strips_dec22.md)
in the actual vacuum measure. Every other bond in the local
polynomial expansion is outside the cuts. Count each such
factor as a one-step carrier, paying at most $\exp(C_1L)$
in coefficients and dimensions as in polynomial §3. For each
cut replace the insertion's common argument by its own Haar
variable. The total error with any nonconstant Fourier
component on a cut is bounded by
$$
              C\beta^D\exp(C_1 L-c_3P/\beta).
$$
Here the signed transfer at periods $36(3^{3j})^2=N$ uses
$Z_2/Z_1\le2$ on the stated mass interval, independently of
the external dilation. The estimate pays every fixed power
of $N$ since $P/\beta\ge\beta^5$.

In the remaining term, condition on the actual links and on
the fresh incoming argument. Absorb the common prefix of each
outgoing segment into its fresh matrix by Haar invariance.
This removes the incoming argument from all continuing paths,
also for reversed products and observed matrices. They use
the same prefix up to that outgoing cut. The sole remaining
incoming adjoint then integrates to zero. This proves (1)
without any conditional independence assertion for the
original links.

## 2. Counting clusters

Join moving endpoints of mutual distance at most $100P$.
A connected component is attached if one member is within
$100P$ of a fixed endpoint or grid vertex. On the given
physical supports there are boundedly many such fixed sites
in range. For weights $a^{w_i}$ at the moving sites the
integrated position cost of a component, apart from factors
polynomial in $\beta$, is at most
$$
 \begin{cases}
   a^{\sum_{i\ {\rm in\ component}}w_i},&\text{attached},\\
   a^{\sum_{i\ {\rm in\ component}}w_i-4},&\text{unattached}.
 \end{cases}                                                       \tag{2}
$$
Indeed (1) removes unattached singletons to arbitrary power
accuracy. Otherwise choose the first site of an unattached
component at cost $Ca^{-4}$ and count every remaining site
along a spanning tree at cost $C P^4$. An attached component
uses the latter bound already at its first site. Sum over
the bounded number of trees. At retained placements use the
unexpanded polynomial bound and absolute vacuum comparison
from polynomial §§1–2 with the bounded terminal labels.
All absolute values used to discard isolated endpoints are
after integration at each placement. Extra offsets of fixed
polynomial size about a chosen position change only the
polynomial price.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
