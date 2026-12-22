# Counting the independent factors across a held set of links

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **bda9045a3bcda21ecc91c5dc8e1a3fd42c1033ec**.

Use [the local filter](overlap_spatial_filter_dec22.md) and
[the two degree bounds (1)–(5)](overlap_spatial_expansion_dec22.md)
at **b7057b978cce909f4e886097e0a76bbe2ef35576**. The two variables
$X,Y$ are link arrays at axial distance at least $d$,
$W$ is the entire remainder. In particular $r=\lceil C_1\ell/\omega\rceil$
is the bin size, $k=\lfloor d/200\rfloor$ and $K,K'$ are the
two degree limits. The exponent $K'$ is much smaller than $K$
at $d\ge\beta^{12}$. Use $N=32\cdot3^i$, $V=N^4$, $A=N^3$,
with the same coupling, original thermal spin and one Majorana power.

## 1. Separation before taking a square root

At every fixed admissible $W$ there is a representation by bounded
measurable complex functions
$$
 F_*(X,Y)=\sum_{\substack{1\le j\le R\\{\rm products}}}
                           u_j(X)v_j(Y),\qquad
 \boxed{\displaystyle
 \log(2+R)\le C\left(\log V+\frac{r}{d}
                                   (\ell K+\beta K')\right).}        \tag{1}
$$
There is no condition on the size of the factors in (1) as a
function of $N$. The statement applies to the sum of complex
coefficients, including all cancellations.

Order all indices of the matrix (1) of the degree bounds by their
axial bin, using any fixed order inside one bin. Expand its determinant
using entries of the weighted difference from the identity and
the undeformed identity separately. Equivalently, choose a principal
minor and a permutation on its selected slots. Each term kept in
$F_*$ has the bounds
$$
  \sum_{e\ {\rm short}}(1+\delta_e)\le K,\qquad
  \sum_{e\ {\rm long}}(1+\delta_e)
                       +k\#\{e\ {\rm auxiliary}\}\le K'             \tag{2}
$$
on selected entries $e$, with $\delta_e$ the absolute bin
difference. Undeformed diagonal entries cost nothing. Every entry
has $\delta_e\le 1+3k/r\le k$ eventually by its site range,
so (2) controls the total number of bin crossings, with multiplicity,
by $K$ for short and $K'$ for long and auxiliary entries together.

Use candidate cuts at the gaps following integer bins $b$ with
$d/(3r)\le b\le 2d/(3r)$. There are at least $d/(4r)$ for large
$N$. At one cut call an entry crossing if one index is at bin
$\le b$ and the other at bin $>b$. Call the cut good for this
term if the two counts of crossing entries, short and remaining,
are respectively at most
$$
                16rK/d,\qquad 16rK'/d .                            \tag{3}
$$
The sum over candidate cuts is bounded by the total just estimated.
Fewer than or equal to half the candidates can fail at least one
test. Assign the term to the **first** good cut. For this cut every
entry with column on the left is independent of $Y$ and every
entry with column on the right is independent of $X$. In fact
every crossing entry is independent of **both**, since its column
is at least $d/3-3k-2r$ in axial distance from either variable
set, and the radius of link dependence is at most $4k$.

## 2. Specifying a crossing without a list of ordered pairs

At the selected cut record the subsets of crossing row and column
slots on each side separately, distinguishing short from remaining
entries. For each of the following four rectangles record its pair
of total degrees in (2): left to left, left to right, right to left
and right to right. These integer records have at most $(1+K)^{8}$
possibilities. They enforce the truncation at the level of grouped
terms.

These data contribute **one** product to (1). To verify this,
group the rows and columns by the two sides and the indicated
crossings. A fixed permutation of each of the two orders makes the
four assignment rectangles disjoint square blocks, ignoring
inconsistent records. A crossing rectangle is further split by
the two recorded types. Each retained permutation is a product of
permutations inside the blocks, with sign their product times the
fixed sign of the two reorderings. Use undeformed diagonals only
where they belong in the original order. The choices in the two
crossing blocks use only $W$ and the recorded degrees, and may
be summed including their signs. There is no factorial cost for
matching endpoints. For every earlier candidate cut, all entries
within the right side contribute zero to its count. A crossing at
the current cut contributes to the earlier count precisely when
its **left** endpoint is at or below the earlier cut. Its type is
recorded at this endpoint. Thus failure of every earlier candidate
depends only on the recorded data and on the choices internal to
the left block. Enforce it in that block's sum. The remaining
internal right sum is independent. This proves the stated
factorization, including the assignment to the first good cut.

## 3. Number of records

The full slot universe has size $12V(1+\lceil V^2\rceil)$.
Thus the choices involving remaining crossings cost at most
$C(1+rK'/d)\log V$ in the logarithm, even by listing endpoints.
For short crossings, both endpoint sets are physical slots
within $\lceil\beta^8\rceil+1$ bins of the indicated cut.
There are at most
$$
                 C(V/d) r(1+\beta^8)                               \tag{4}
$$
such slots. To see this, if $r(1+\beta^8)\ge d/20$, use $12V$.
Otherwise every eligible axial coordinate belongs to a gap in
the endpoints of $X$ of length at least $d/3$. There are at most
$3N/d$ such gaps on the circle. The distance to the nearest
endpoint increases and then decreases in each gap with slope
one in modulus, allowing the two central ties. The bin window
therefore contains at most $C r(1+\beta^8)$ coordinates per gap.
Multiply by $12A$. The capped region at distance $d$ is outside
this window in the second case.

For a universe of size $U$ the number of subsets of cardinality
at most $j\ge1$ is bounded by $(e(1+U/j))^j$, by expanding
$(1+j/(U+j))^U$ and retaining terms through $j$.
Here $j=\lceil16rK/d\rceil$, and (4) gives
$$
   \log(1+U/j)\le
         \log(1+C(1+\beta^8)V/K)\le C\ell .
$$
Consequently the short choices cost $C(1+rK/d)\ell$ in the
logarithm. The cut index and degree records cost $C\log V$.
Use $\log V\le C\beta$ to get (1). Counting all short endpoints
in the full-volume universe would lose a factor of order
$\log N$ precisely on the largest separations.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
