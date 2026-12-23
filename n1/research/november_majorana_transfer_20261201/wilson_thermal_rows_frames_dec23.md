# Mixed terminal paths and the signed continuum contact

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14 and C18 at D01–D04, D10 and E10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the original action and two domains](wilson_thermal_rows_target_dec23.md)
and [the site norm (1)–(2)](wilson_thermal_rows_series_dec23.md)
at **45f6d24e16347f03e21ece6a2e8c2ed77ded0076**.

## 1. Three choices at every site

On the same nested cells take independently for each tag one
of the following corner-to-site paths, acting in reverse on
the spinor.

* Use the actual interleaved terminal tree, in descending
  ternary places and order $t,x,y,z$ at each place.
* Use the four runs $x,y,z,t$, as for the physical clover in
  [six planes §1](wilson_magnetic_cells_dec23.md).
* For fine offsets $x,y,z,t$ use six runs $y,z,x,t,x,t$
  with lengths $y,z,(x-P)_+,(t-P)_+,\min(x,P),\min(t,P)$.
  Use the same integer $\lceil\beta^{14}\rceil\le P\le\sqrt b$
  throughout a word. The comparison includes this second
  spatial order with its short final pair of runs.

Take the edges $W$ of [paths §2](wilson_thermal_rows_paths_dec23.md),
including the finest-grid edges in the fixed enlarged box.
Write $G_{ij'}$ for the following matrix at a mixed pair
on one site. Its orientation is from the corner of ordinary
tag $j'$ to that of equation tag $i$.

* For two trees use the descending path between the two
  nested cell corners in that orientation, with the original
  spin sign.
* For two four-run paths agreeing in corner coordinates
  $y,z,t$, use the straight connector in $x$. For two six-run
  paths agreeing in corner coordinates $z,x,t$, use the
  straight connector in $y$. The zero-length connector
  means identity in each of these rules and for two trees.
* Use zero in all remaining cases.

Every nonzero connector is a word in a bounded number of the
fixed physical grid edges and their inverses. Hence it uses
the actual terminal values, including any repeated uses in
other pairs. With component covectors as in the target let
$E(W)$ be the exterior exponential with only mixed entries
$$
                     -a^4 G_{ij'}(W) C^{-1}                         \tag{1}
$$
at coincident sites. The color maps commute with the spin
charge. In the site norm at $R_1,R_2\le R$ we have
$$
 \boxed{\displaystyle
 \|H-E\|_r+\|H/H_\emptyset-E\|_r
     \le C_R\left(a B^8+aP+P^{-1}\right),\qquad B=\lceil\beta^6\rceil .} \tag{2}
$$
The estimate holds at the given $a$ with **site tags** on both
sides, including an independent choice from the three types
at every site. For a subset of observations first integrate
both numerator densities and the vacuum over the omitted edges.
Use the ratio of the resulting densities for the second term
and the marginal of $E$ for its comparison.

## 2. The connector in a pair

We give the proof inside the signed integral. At a pair of
tree endpoints at the same site all digits below the width of
the smaller cell cancel from the product $R_{i,v}R_{j',v}^T$.
The remaining digits to its lower corner give the stated
coarse path, also when the widths coincide. For all paths
exclude positions within $3P$ of any finest-grid coordinate
plane. Their $a^4$ volume is at most $C aP$.

For two six-run paths cancel the final $x,t$ segments of
length $P$ first. The two paths now have one common direction
order $y,z,x,t$ and common endpoint shifted down by $P$
in $x,t$. Two four-run paths have order $x,y,z,t$ with
unshifted endpoint. If the relevant corners differ, take
the last direction in the common order with differing
coordinates. All subsequent runs coincide and cancel.
The two runs on this one line reduce to a straight connector
of length at least the smallest fine cell width. For the
first direction this gives exactly (1). For a later direction
the connector is used only once after cancellation, and its
line has a transverse coordinate equal to a site coordinate
or that coordinate minus $P$. Call this a moving line.
If the corners agree there is complete cancellation.

For four against six runs the last six-run $x$ segment of
length $P$ has time equal to the site time minus $P$.
The other $x$ runs lie at grid times. For a tree against
either other type use $D=3^{\lfloor\log_3(P/10)\rfloor}$.
Exclude also tree endpoints whose first spatial offset
is divisible by $D$, a volume at most $C/P$. At all
remaining sites a spatial move of the tree occurs at a
place less than $D$. After reaching the final spatial line
the total time remaining in the lower digits is less than
$D$. Thus the part of the other path on that line between
the final time minus $P$ and the final time minus
$\lceil P/2\rceil$ is traversed only once. Each zero case
in (1) therefore has a private moving interval in the pair
of length at least $P/3$, away from the observed grid edges.
All time coordinates in this argument use the common lift.

## 3. Other tags, Fourier summation and limits

Expand in labeled assignments of $k$ mixed pairs alone,
since the ordinary surplus costs $C_R a B^8$. If every pair
uses a surviving connector and no site is excluded, the
corresponding integrand is exactly the connector product
times the vacuum. Compare first with $H_\emptyset E$.
Otherwise, at a nonexcluded assignment containing a zero
case, mark one of its moving intervals. If another pair's
path uses that line anywhere, then, holding the latter pair
fixed, the first site has a coordinate fixed on each possible
coincident line. There are at most $C(1+\log b)$ parallel
lines on the other pair and a fixed finite number of
cells, widths and path types for the first. This gives
physical volume at most $C a(1+\log b)$ for that first site.
The count also holds for paths chosen separately per tag
and site by taking the union over the three possible types
and fixed widths. Include repeated and coincident pairs
in this count.

On the exceptional positions [paths (2)](wilson_thermal_rows_paths_dec23.md)
with no marked intervals bounds the physical Fourier norm
by $C^{1+2k}(1+2k)^{D_s}$, enlarging the fixed exponent if
needed. A product of surviving connector entries has norm
at most $C^{2k}$ by the submultiplication there: each fixed
grid adjoint entry has finite Fourier support, and the number
of edges per connector is bounded. This bounds also its
product with the vacuum. On the other assignments with a
zero case use paths (2) with the one private straight interval
to gain $C e^{-cP/\beta}$, splitting the reduced path at
its ends. In particular the signs and the gauge integration
have been retained up to this gain. The norm of the difference
at order $k$ is at most
$$
 C^{1+2k}(1+2k)^{D_s}
       \frac{(R_1R_2)^k}{k!}
  \left[k(aP+P^{-1})+k^2a(1+\log b)+e^{-cP/\beta}\right].
$$
Here the $1/k!$ is the independent pair labeling of series
§3. The right side sums to at most $C_R(aP+P^{-1})$.
Since $\|E\|_r\le e^{C R^2}$, the vacuum estimate of paths
§2 and its inverse bound give (2). Haar marginalization
discards all Fourier lists nonzero on a removed edge and
has norm at most one. Apply the same vacuum inversion to
the marginal, proving the subset assertion.

For fixed physical tests which are Lipschitz separately in
their respective cells, smear the local tags and use one
choice of width and type per smeared tag. In (1) the continuum
source entry becomes
$$
        -\int f_i(X)^T G_{ij'}(W) C^{-1} f_{j'}(X)\,d^4X .           \tag{3}
$$
The sum of the coefficient errors at summable radii on
unit test balls increases by at most $C_R a$, by quadrature
on each finest cell and the exponential difference estimate.
In ordered fields, $k$ equations followed by $k$ ordinary
rows give $(-1)^{k(k-1)/2}$ times the determinant of the
**negative** of (3). Indeed the mixed exponential first
gives that sign times the determinant of (3) in sources,
and the $2k$ fields have conversion sign $(-1)^k$.
Use a common independent probability Haar variable on each
distinct observed edge. Further subdivision preserves this
prescription by Haar convolution. For any fixed smooth joint
test the same determinant expansion identifies the two
positions of each pair and integrates a four-volume for each.
The error is bounded by the right side of (2) times a
fixed-order constant and the $C^1$ norm on the support.
The site expansion bounds its supremum, and the first
derivatives control just the quadrature.

Two pairs with a common nonconstant straight connector
can have nonzero joint reading even when each entry has
zero mean. With disjoint pair supports eliminating exchange
and a single common real diagonal adjoint entry this color
factor is $\int D_2(W)_{ii}^2\,dW=1/3$ in the real orthogonal
frame. The limit retains the common paths, exact diagonals
and their signs. It gives zero separated ordinary propagation.
It neither calibrates the physical mass nor compares the
two spin divisors inside the open cubic search window.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
