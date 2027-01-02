# Conditional passages and projections of translated trees

OpenAI Codex, 2027-01-01. C14. Use [buffers](buffers.md) throughout.
The order of the four axes in each descending tree can be any
one fixed permutation. Use common AP signs in scalar products
after lifting the sites. Write $\delta,\eta,L,d$ as there and
$P=N^3/2$ for one parity's line count. In this proof variation
distance of probabilities is the supremum over events.

## 1. Replacing one occurrence

We transfer [passage §§1–3](../../research/overlap_adjoint_20261205/overlap_thermal_probe_passage_dec24.md).
On $L$ axial bond starts as in buffers §2, assume a reading
of modulus at most one depends on the specified line only via
its product. If it uses at most $q$ other specified free lines,
the expectation changes by at most
\[
               C(1+q)\sqrt\delta                                 \tag{1}
\]
when that product is replaced by independent Haar, all remaining
links kept in their original marginal. Dependence on the exterior
links is unrestricted. A second form of (1) bounds
$|\mathbb E_m\langle v,B_t w\rangle|$ by the same quantity
when every occupied site of $v$ uses that product once in
the adjoint, in either orientation, and $w$ avoids that line.
Here $v,w$ have counting norms at most one at all links, with
fixed site bounds of squared sum at most one. Their site paths
use at most $q$ other free lines **each**. The second form
does not limit how many free lines occur in the two columns
taken as a whole.

Give the lines independent uniform priorities. Given priority
$u$ for the specified one, keep the random set $J$ of other
lines with smaller priority. Let $H(u)$ be the mean conditional
divergence of that line from its pure law given the exterior,
$J$ and its values, and in the second test also $z$ from
buffers §2. By the chain rule $\int_0^1 H(u)du\le C\delta$.
Indeed summing over all $P$ target lines gives buffers (2).
Transverse translations preserving parity act transitively
and unitarily on the AP Gaussian, hence equality of these
integrals. No profile enters the conditioning.

Retain the actual field on $J$ and the target line and fill
the others independently from the pure conditional. Compare
with retaining just $J$, filling also the target line independently.
Use the actual exterior in both, and in the second test keep the
original $z$ and evaluate
$\langle v,z\rangle\langle z,w\rangle-2\langle v,w\rangle$.
The second moments of this reading are bounded in both
experiments. One can first sample the physical field, then
the replacements without using $z$, then $z$ at the physical
field. Both projections have conditional variance at most
three. For each fixed subset the squared expectation change
is bounded by a constant times the divergence by splitting
the density difference into the product of the sum and
difference of square roots, using Cauchy–Schwarz and
$-2\log x\ge2(1-x)$. Thus the mean change $p(u)$ satisfies
$|p(u)|^2\le C H(u)$. It is polynomial of degree at most
$2q$ by expanding in the two sites and averaging the Bernoulli
choices there, or of degree $\le q$ in the first test.
Shifted orthonormal Legendre polynomials give
$|p(1)|^2\le(2q+1)^2\int_0^1|p(u)|^2du$.
At one only the target is replaced. Replace its pure product
by Haar at the additional mean cost of buffers §3. In the
second experiment integrating the Gaussian leaves the original
$B_t$ and the replaced columns, so this last cost uses the
unit operator bound. Haar kills the single adjoint since there
is no invariant vector. This proves (1).

On a descending path of side $b\le N/32$ read the site offsets
in base three in decreasing places. At each place take the four
digit runs in the fixed axis order. In any axial interval of
length $L$ this path meets at most $C\ell$ lines in that
direction. The smaller places contribute $O(\log L)$ runs,
while at larger places each nonempty axial span has length
at least $L$ and the spans are disjoint. A lift through the
seam costs at most two such lists. The first form of (1)
therefore also handles readings of products of a bounded
number of these paths.

## 2. Information shared by different product lengths

Compare [rotation](../../research/overlap_adjoint_20261205/overlap_thermal_probe_rotation_dec24.md)
and [binary chain](../../research/overlap_adjoint_20261205/overlap_thermal_probe_chain_dec24.md).
Take $2^k$ windows of $L$ starts spaced by $16d$ on one axis,
$16d\,2^k\le N/4$. Free all window links on one parity of
lines, and denote their exterior by $W$. Group the windows
in consecutive blocks of $2^h$ at height $h$, starting at
the first. For a block $J$ and line $i$ take the full
fundamental product $U_{J,i}$ spanning its windows, including
every frozen connector. Order the lines once. Let $v_J$ be
the average over the $P$ lines of the expected squared
variation distance from Haar of its conditional product
law given all links outside the block's free bonds and
all earlier lines of the block. Then
\[
             \sum_{h=0}^k\operatorname{av}_{J\text{ at }h} v_J
                   \le C(\delta+(k+1)\eta).                        \tag{2}
\]

First use conditioning $\mathcal F_i$ consisting of $W$
and earlier lines of **all** windows. At height zero the
average divergence from Haar is at most $C\delta$.
Giving the other windows also can only increase the
conditional divergence of the free bonds from their pure
product, since their staples are fixed by $W$. Use buffers
(2), the chain rule, data processing to the product and
the bound on the expected log supremum in buffers §3.
The same reasoning ensures finiteness of joint product
divergences at each fixed cutoff. The physical density
is bounded above and below relative to pure there by
positivity and $m>0$.

For a block $J$ denote its free arrays by $A$ and all
other free arrays by $B$, with subscripts for lines.
The span of $J$ enlarged by $d$ at both ends admits the
two separating buffers and all required margins. Thus
$I(A:B\mid W)\le C P\eta$. In its chain rule by line,
the conditional reference is the product of the two
marginal conditionals given $W,A_{<i}$ and $W,B_{<i}$
respectively. Dropping the two marginal divergences
bounds $\sum_i I(A_i:B_i\mid\mathcal F_i)$ by $C P\eta$.
In particular this bounds the mean mutual information of
any two child products given $\mathcal F_i$, by cutting
the first child from everything else.

For two SU(3) variables $X,Y$ and $Z=XY$ with finite
joint divergence from Haar write $D_X,D_Y,D_Z$ for
marginal divergences. Then
\[
 \|\mathcal L(Z)-dg\|_{\rm TV}^2
 \le C[(D_X+D_Y)/2-D_Z+2I(X:Y)] .
\]
Both changes to $(X,Z)$ and $(Y,Z)$ preserve product Haar,
so the bracket is $I(X:Y)+(I(X:Z)+I(Y:Z))/2$.
For completeness, put $e^2$ equal to the sum of the three
informations. By Pinsker and conditioning, the mean
distance of $x\mathcal L(Y)$ to $\mathcal L(Z)$ for
$x\sim X$ is $\le\sqrt2 e$, and likewise on the right.
With $u=32e<1/100$ the set $H$ of $x$ with distance
$\le u$ has mass at least $15/16$. Choose $y_0$ for the
right estimate within $u$. Thus $\mathcal L(Z)(H y_0)
\ge15/16-u$. All $xx'^{-1}$ for $x,x'\in H$ move the
law of $Z$ by at most $2u$. If $g$ moved it by $5u$,
$Hy_0$ and $gHy_0$ would be disjoint yet their masses
would sum to more than one. Translation continuity of
densities and connectedness of SU(3) give the bound
$5u$ everywhere. Average over Haar. The zero case follows
by taking $u$ to zero and larger $e$ uses the bound one.
A fixed middle connector is absorbed into $X$.

Apply this inequality at common conditioning $\mathcal F_i$
and telescope over heights. The leaves use Pinsker. Finally
the information needed to restore $B$ for each block is
\[
 \sum_i I(A_i:B\mid W,A_{<i},B_{<i})
 \le\sum_i I(A_i:B\mid W,A_{<i})=I(A:B\mid W).
\]
Use Pinsker and the squared triangle inequality and average.
This proves (2). A squared HS conditional adjoint mean
costs at most $256$ times squared variation distance,
since all 64 entries are bounded by one and Haar centered.

## 3. Translated columns in a common field

Use [the translated construction](../../research/overlap_adjoint_20261205/overlap_thermal_probe_translates_dec24.md)
and [the projection bound](../../research/overlap_adjoint_20261205/overlap_thermal_probe_rank_dec24.md).
We give the argument because sharing the field and revealing
the lines in the same order are essential. Take any distinct
origins $\tau$ of side-$n$ descending cells, with ternary
$\alpha^{10000}\le n\le N/32$. At each origin take a column
$v_\tau$ transported back from deterministic data of norm
$\le n^{-2}$ per site, supported on its cell, with that
same bound on the column entries. Data may vary with origin.
For $M$ such origins and any field-dependent orthogonal
projection $\Pi$ of rank $r'$ with
$\mathbb E_m r'/M\le C\alpha^4/n$ we claim
\[
 \frac1M\sum_\tau\mathbb E_m\|\Pi v_\tau\|^2
 \le C\ell^{30}\left[\frac{\delta}{1+\log n}
                               +\eta+\alpha^{-8}\right].           \tag{3}
\]

Fix an axis $\mu$, another $\nu$, and ternary $q$ between
$n^{1/8}/3$ and $n^{7/8}$. For $J=\lceil60\log\alpha\rceil$,
$h=3q\,27^j$, $0\le j<J$, take the first successful test
on the site's offsets. Require the digit at $3h$ along $\nu$
and that at $h$ along $\mu$ nonzero and that at $h/3$ along
$\mu$ zero. The digit tests are disjoint and all fit since
$h\le C q\alpha^{205}$ and $9h\le n$. Failure contributes
squared norm $\le(23/27)^J\le\alpha^{-8}$ per column.
Fix a success label $j$.

Take the largest $k$ with $16d\,2^k\le n^{1/16}$.
By $n\ge\alpha^{10000}$, $k+1\ge c(1+\log n)$.
Exclude transverse lines whose $\nu$ coordinate lies
in $[s,s+h)$ modulo $9h$, with a common phase $s$.
In (2) order these first, then selected lines, uniformly
within each group, separately on each parity. Average
the squared conditional mean of the adjoint product over
all lines, counting zero on excluded lines. By axial
translation all nodes of one height have the same cost.
The averaged cost is unchanged under phase translation
by transverse translation of both parities. Thus at
one common height the cost is $\le C e_n$ where
$e_n=\delta/(1+\log n)+\eta$. For a specified line
and uniform phase this is also the bound by translation.
A phase with atoms $\le3/h$ costs at most $27$ times
as much. Use the chosen block with its full connectors
as the tested piece, of span $\le n^{1/16}<h/9$.

For this $j$ partition origins by the half period of
their lifted $\mu$ position and their intervals
$[a',a'+h/9)$ modulo $h$ along $\mu$ and
$[b',b'+h/3)$ modulo $9h$ along $\nu$, starting at
multiples of their lengths. There are at most $486$
classes. Within one class set $s=b'-i$ for $i$ uniform
among $0,\ldots,h/3-1$. Start the tested blocks at
$a'+lh+2h/3$ for integral $l$ along the lifted half
period enlarged by $n$ to the right and by $h$ on
both sides. The total span is below a period. Free the
windows of the selected lines, fixing all connectors.
Reveal in increasing axial positions and at each position
in uniform random order over selected lines of both
parities together. For a tested piece on line $i$ write
$M_i$ for its conditional mean rotation before revelation.
The expected squared HS norm, with selection indicator,
is $\le C e_n$. Indeed the conditioning can be enlarged
to the full exterior for this position and parity,
including unselected lines, and the preceding selected
lines on that parity. It contains all earlier reveals and
fixed links. Conditional Jensen and the excluded-first
estimate give the claim.

Every site in the success class has a final selected
piece in the last step of length $h$ in its $\mu$ run
at place $h$. Earlier places $\ge9h$ have transverse
coordinate $\tau_\nu$ modulo $9h$, hence excluded. At
place $h$ that coordinate has shifted by between $3h$
and $8h$ because the digit at $3h$ is complete. This
holds for either ordering of $\mu,\nu$ at $h$.
The tested piece lies in the last half of a full step
of length $h$ and ends before the next step. Later
advance is below $h/3$. Other selected occurrences,
including those from place $3h$, are revealed earlier.
Replace the last rotation by $R_i-M_i$, transposing
if needed, to obtain the column $w_\tau$ on the success
set. The AP signs are deterministic. The squared error
from that restricted column costs $\le C e_n$ on average.
Each resulting site value has conditional mean zero
before its last reveal and norm $\le2n^{-2}$.

If two origins in the class differ modulo $q$ in some
transverse coordinate, their last lines differ since the
transverse positions equal their respective origins modulo
$h$. Last pieces on a given column are inside the width-$9h$
cells of the corresponding sites. In the expansion of
$|\langle w_\tau,w_{\tau'}\rangle|^2$, at site pairs of
torus maximum distance greater than $9h$ the four last
reveals are distinct. The latest one is centered with
the others measurable. All remaining terms together
therefore give
$\mathbb E|\langle w_\tau,w_{\tau'}\rangle|^2\le C(h/n)^4$
by counting at most $C n^4h^4$ pairs.

## 4. The rank estimate

For a partition of the origins suppress off-part entries
in their Gram matrix. Denote the supremum over the data
of the expectation of the sum of its largest $r'$ eigenvalues
divided by $M$ by $H(\mathcal P)$. The rank is held fixed
as a function of the field. With no partition this bounds
the left side of (3) by the maximum trace principle applied
to the column matrix times its adjoint. A refinement decreases
the eigenvalue sum by convexity and sign averaging. Conversely
a split into at most $l$ classes costs at most $l$ in the
reverse inequality by the squared triangle inequality.
The same factor applies to a sum of $l$ column lists
compared to the sum of their Gram matrices.

Take $q_j$ the largest ternary power through $n^{j/8}$,
$j=0,\ldots,7$. At step $j\ge1$ assume congruence modulo
$q_{j-1}$ in every coordinate inside each part.
Refine $\mathcal P$ to $\mathcal Q$ by transverse congruence
modulo $q_j$ for one chosen axis. Apply §3 with $q=q_j$.
Split into $J$ success lists and the remainder. On each
success list first split by its bounded classes.
Changing to its centered list and back costs fixed factors
and $C e_n$ in normalized error traces. For the centered
list deleting the new off-part entries gives a matrix
difference $E'$ satisfying
\[
 M^{-1}\mathbb E\|E'\|_{\rm HS}^2
    \le C(n/q_{j-1})^4(h/n)^4
    \le C\alpha^{820} n^{1/2}.
\]
Only intersecting cells can contribute. The eigenvalue
sum changes by at most $\sqrt{r'}\|E'\|_{\rm HS}$ by
the maximum trace principle. Thus its normalized expected
cost is at most $C\alpha^{412} n^{-1/4}\le C\alpha^{-8}$.
Return to deterministic restricted data before dropping
the extra bounded classes. They are admissible in the
supremum. Summing gives
$H(\mathcal P)\le C\ell^2(H(\mathcal Q)+e_n+\alpha^{-8})$.
Use two different axes at each $j$ to get congruence in
all four coordinates. After fourteen refinements each
row has at most $C(n/q_7)^4\le C n^{1/2}$ nonzero entries
of size at most one. The final bound is
$C n^{1/2}\mathbb E r'/M\le C\alpha^4 n^{-1/2}$. Iterating
proves (3), with the same projection over every origin.
