# Counting Wilson source coefficients with arbitrary degree and fixed radii

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
and C18. Li Botao, operator. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. [Input](wilson_cell_target_dec22.md).

## 1. The site weights

We prove [series (4)](wilson_cell_series_dec22.md) using the
[rotation calculation](wilson_cell_rotation_dec22.md). Work
after the exact equation assignment in series §3. Bound products
of all remaining numerical weights, with a common constant $C$
per occurrence for color and spin entries, Haar matrix entries,
clover expansion, signs, coefficient weights $R$ and the carrier
bounds in [segments (1)](wilson_cell_strips_dec22.md).
The factor two of that estimate is paid once on the whole word.
Use
$$
          w=C a^2\sqrt\beta,\qquad w'=C a^{5/2},\qquad
          \eta=C_1 B^4 w ,\qquad V_B=C_2 a^{-4} B^{-4}.             \tag{1}
$$
Here $w,w'$ bound one curvature and one ordinary occurrence
respectively. $V_B$ bounds the number of small vertices in the
selected large cells. Constants can depend on the support and the
fixed data of series §2. For this proof enlarge $C_1,C_2$ as
needed by fixed factors. Both $\eta$ and $N^D e^{-c B/\beta}$
tend to zero for every fixed $D,c>0$ by series (1).

At one cell the degree $p\ge1$ costs at most $\eta^p$ before any
attenuation. Indeed use products of the linear exponential, the
quadratic exponential with coefficient $-1+t_z$, and the ordinary
tag exponential. For $i$ single curvatures, $k$ quadratic factors
and $l$ ordinary rows one has $i+2k+l=p$. Sum over their ordered
positions in the cell, allowing repetitions, at the displayed
weights. The series coefficients are bounded by
$C^p/(i!k!l!)$ including $\|1-t_z\|\le1+\beta^{-5}$; the number
of such triples is at most exponential in $p$. This counts
ordered positions in each power directly. No enumeration of
pairings of an already fixed list of $p$ external labels is needed.
After taking coefficients the absolute sum is bounded by the same
majorant, by triangle inequality. The cancellation at degree two
in rotations §2 is taken **before** the absolute sum. The same
argument applies with independent tags at every site and to the
comparison series. At an origin of $T$ its nonempty subset of
at most four outgoing edges costs at most $C e^{-c B/\beta}$
after summation, by rotations (1). Fixed assigned equations
are separately charged $C_R a^{3/2}$ each with no position sum.

## 2. Connected sets without fixed vertices or Fourier remainders

Call such a set ordinary in this proof. The graph of marked small
corners in rotations §2 has bounded degree independent of all
lengths. For a given first vertex the number of connected subsets
of size $n$ containing it is at most $C^n$. For example choose a
spanning tree and follow its doubled edges from that vertex.
The walk of length $2n-2$ determines the visited set.
The estimate holds for both rectangles and cubes. Explicitly,
the maximum number of neighbors is at most $17^4-1$. For total
degree $p$ in an ordinary set of $n$ marked cells the joint
bound before the sums in (2) is
$$
        V_B(17^4)^{2n-2}\binom{p-1}{n-1}\eta^p,\qquad 1\le n\le p .
$$
For $p\ge3$ this uses just the other-path estimate of segments (1)
on every occurrence of the set. They can coincide within cells
or share arbitrary retained bonds. Only sets of total degree two
use the attenuation on a relative path.

For total occurrence degree at least three the sum of ordinary
connected-set prices is at most
$$
 CV_B\sum_{\substack{p\ge3\\ {\rm occurrence\ degrees}}}(C\eta)^p
                  \le C a^2 B^8\beta^{3/2}.                         \tag{2}
$$
Indeed each vertex has positive degree and the compositions of $p$
into positive parts number at most $2^p$. At total degree one
the price is zero. At total degree two there are three cases.

* A pair in two distinct cells costs in total, by rotations (3),
  $C V_B w^2\beta^8\le C B^{-4}\beta^9$. There are only boundedly
  many second cells given the first.
* In a single cell a pair involving an ordinary row costs in total
  $C V_B w w' B^4\beta^4\le C a^{1/2}\beta^{9/2}$ by rotations (2),
  since $w'\le w$.
* In a single cell two curvatures cost zero except for the common
  term $t_z\mathcal Q_z$. Its total price is at most
  $C V_B\beta^{-5}w^2 B^4\beta^4\le C$. This term is identical
  before the integration in both series, and remains integrated
  with every other factor.

These are estimates of simultaneous products of the indicated
prices. In particular they do not follow by multiplying estimates
of separate scalar expectations. The selection of the long pieces
for *all* separated two-occurrence sets, followed by (1) of the
segment proof, is what permits the multiplication.

## 3. Fixed vertices, nonconstant cuts and the full sum

For sets containing an origin of $T$ but no fixed vertex, choose
one such origin as the first vertex and retain its price. There
are at most $V_B$ choices. A further vertex has summed price at
most $C\eta+C e^{-cB/\beta}$. Summing the walks gives at most
$C V_B e^{-c B/\beta}$ for these sets together. A vertex within
one of an occupied cell was kept out of $T$ by construction, so
the two types do not overlap.

There is a bounded number of fixed vertices, independently of
the long side. For a connected set meeting them, start the walk
at one of those vertices, and designate the at most fixed number
of other fixed positions on it. Each remaining vertex costs at
most $C(\eta+e^{-cB/\beta})$. The factor for the designations
is at most exponential in the walk length with a fixed constant.
A fixed vertex with no occurrence costs one. A fixed vertex
with positive degree costs at most $C\eta$ after summation.
Thus the total for such sets is bounded, and the part with
any occupation or Fourier remainder costs at most
$C(\eta+e^{-cB/\beta})$. With any assigned equation the entire
price gains at least $a^{3/2}$ up to constants. The polynomial
in $\beta$ in rotations §4 is needed only on these exceptional
terms. Since there are only boundedly many affected terminal
products in that case, increasing a fixed $D$ suffices. As
$a^{3/2}$ need not be smaller than $a^2 B^4$ for every $B$,
absorb $C a^{3/2}\beta^D$ in $C a^{1/2}\beta^{9/2}$ for large
$N$. The nonzero labels on the free terminal pieces cost a
further $C N^{B_0} e^{-cB/\beta}$.

For precision about this summation, for each connected subset
use the nonnegative price just obtained, summing its local marks
and positions, with the bounded powers per occurrence included.
For a disjoint collection of these sets their product bounds the
whole integrated coefficient up to the fixed common factors.
Selections ruled out by the grid are simply omitted. Summing
over collections costs at most the exponential of the sum of
all these prices, by dropping incompatibilities and using ordered
lists divided by their factorials. The sum of prices is bounded
by §§1–3. For the subseries with a specified kind of exceptional
set retain one such set first and apply the same exponential
bound to the others. Apply the global polynomial observation
price only after this step to the terms specified above.
This gives a constant for the comparison reading.

For the difference, strip off the common mixed contact and take
the terms with no fixed assignment. The only surviving collections
without an error factor have just the common one-cell
$t_z\mathcal Q_z$ pairs, zero elsewhere, in both series.
The choice of cut edges at the same placements agrees because it
uses occupancy and fixed positions, not a decomposition of a
quadratic coefficient. The common terms cancel, with identical
local links, crossings, and $O$. The remaining prices are exactly
those of series (4), also after restoring the bounded contact
exponential. To replace the comparison density by its average
keep only the nonzero observed Fourier lists in its difference.
These pay the free or exceptional observation costs of §3.
This proves all of (4). The majorants sum the absolute coefficient
series at each sufficiently large cutoff, so all arguments can
first be applied to individual finite polynomial degrees.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
