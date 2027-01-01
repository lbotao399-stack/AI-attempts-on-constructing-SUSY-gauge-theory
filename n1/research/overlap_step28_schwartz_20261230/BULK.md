# The massless vacuum and pure Wilson pressures

[Guide](README.md) · [Lower bound on the loss](PRESSURE.md) · [Action localization](ACTION.md) · [Proof audit](VERIFY.md)

Fix any article cutoff $c$ satisfying `Paper.IsCutoff`. Write $V=N^4$
for the number of coarse cells. The fine torus has $16V$ sites and
$96V$ plaquettes. Use the normalized product Haar measure, the full
fine Wilson weight $w_\beta$, and the article's four antiperiodic cuts.
On the support of $w_\beta$ let $p$ be the real massless Pfaffian
divided by its reference orientation. In [the original variables](ChargeLimit/MinorPartition.lean)
the two partition functions are

\[
 Z_W=\int w_\beta\,dU,\qquad Z_0=\int w_\beta p\,dU .
\]

The vacuum Berezin integral equals $Z_0$ times `massIntegral N`.
Both scalar masses are strictly positive. Set
$F=96\beta V-72V\log\beta$. There are $\beta_0\ge1$ and $K>0$
depending only on $c$ such that for **every** $N\ge1$ and $\beta\ge\beta_0$,

\[
 F-KV-\tfrac32\log\beta
 \ \le\ \log Z_0\ \le\ \log Z_W\
 \le\ F+KV+\tfrac92\log\beta .
\]

See [`Bulk.pressure`](ChargeLimit/Bulk/Bounds.lean).
For every scaling path in the article, both ratios
$(96\beta V-\log Z)/(V\log\beta)$ tend to $72$, with no relative
growth condition on the two diverging parameters
([`pressures`](ChargeLimit/Bulk/EndPoint.lean)). For $N\ge3$,

\[
 e^{3V/98}\le Z_W/Z_0 \le e^{2KV}\beta^6 .
\]

[`two_sided`](ChargeLimit/Bulk/Comparison.lean) combines the new upper
bound with the fixed-field gap. For instance, $\log\beta=O(V)$ suffices
for the logarithm of the ratio to be of order $V$. The [intensive comparison](FLATPRESSURE.md) sharpens the lower
bound on the loss using the actual free Pfaffian. The matching upper
bound on the massless loss remains open.

## A determinant bound that survives integration

The delicate inequality is the lower bound for $Z_0$. Set
$r=\beta^{-1/2}$. The free inverse grows with $N$ in operator norm.
A small neighborhood obtained by bounding that norm would introduce
a spurious power of the period for each link. The following estimates
instead use a common radius, permitting determinant zeros.

1. On each sufficiently small coarse angular ray $A$, continue the overlap
   determinant to a holomorphic $f(z)$ on $|z|<64$. The real ray scales
   the ordered Pauli angles by $t$. Each hopping increment is a block
   permutation, so the Wilson perturbation is bounded in operator norm
   by a constant times $|z|\|A\|_\infty$. The polar series converges
   with uniform slack. The bounds
   \[
      |f(z)|\le(545^{12})^V,\qquad |f(0)|\ge e^{-3450 V}
   \]
   follow from [the complex estimate](ChargeLimit/Bulk/Analytic.lean)
   and [the free inverse column estimate](ChargeLimit/Bulk/Center.lean).
   For the latter, the squared column norms are bounded by $24^2$.
   Apply the [determinant inequality](ChargeLimit/PressureDet.lean)
   to the inverse and use exact cancellation.
2. For $s_j=(n+j)/(2n)$, $0\le j<n$, the
   [discrete extrapolation bound](ChargeLimit/Bulk/Extrapolate.lean) is
   \[
     |f(0)|\le 8^n\sum_j|f(s_j)|+M4^{-n},\qquad
     M=(545^{12})^V.
   \]
   For the Taylor polynomial of degree below $n$, on the grid of
   mesh $1/(2n)$ the $n$th forward difference vanishes. Induction
   [backwards from $n$ successive values](ChargeLimit/Bulk/Backward.lean)
   bounds the extrapolation by $4^n2^n$ times their maximum. The
   complex disk absorbs this cost in the Taylor error.
   Take $n=kV$ with one fixed $k$. On the real segment
   $|f|=p^2\le p$ by regularity, positivity and the minor estimate.
   Thus [`massless`](ChargeLimit/Bulk/Mass.lean) supplies $a>0$
   such that $\sum_j p(s_j)\ge a^V$ on **every** such ray.
3. Use the true coarse marginal and a continuous bump equal to one
   on the radius-$r$ cube and supported within radius $2r$.
   At any of the samples from a ball of angular radius $c_1r$,
   restrict the $45V$ free links of the [relative tree](FOREST.md)
   to the radius-$r$ cube. All fine plaquettes stay in a positive
   cutoff collar and the action costs at most a constant per cell.
   This gives a factor $r^{135V}$ [on the entire fiber](ChargeLimit/Bulk/Fiber.lean).
   Integrate the grid estimate using the [actual Haar Jacobian](ChargeLimit/Bulk/Integrate.lean).
   Each dilation lies between $1/2$ and $1$, so its cost and the
   sample count fit in a constant to the power $V$. The $4V$ coarse
   links give another $r^{12V}$. The [localized integral](ChargeLimit/Bulk/Cube.lean)
   is at least $e^{96\beta V}a_1^V r^{147V}$ for some $a_1>0$.

## Counting the gauge and curvature factors

On a periodic lattice of side $m$, direct each vertex except the last
corner along its first coordinate $i$ with room to increase. This
gives a spanning tree since the coordinate sum increases at every
step. A fresh independent Haar multiplier at any vertex preserves
the product law. The same [elimination lemma](ChargeLimit/Bulk/Peel.lean)
also works for links, removing one observable at a time when the
remaining ones are unchanged by its multiplier.

* **Coarse orbit.** By [invariance](ChargeLimit/Bulk/Invariant.lean)
  average the localized integral over independent site rotations.
  A nonzero bump requires each transformed tree link to lie within
  $2r$ of the identity. Each restriction is bounded by
  $e^2\exp(-\beta\|g-1\|^2/2)$. The product integrates exactly
  [from lower to higher vertices](ChargeLimit/Bulk/TreeLaw.lean).
  By the cubic Haar volume bound the orbit fraction is at most
  $(C r^3)^{V-1}$. Division gives the [full lower bound](ChargeLimit/Bulk/Lower.lean)
  \[
     Z_0\ \ge\ e^{96\beta V} A^V r^{144V+3}.
  \]
* **Fine plaquettes.** At each nonroot site $x$, use the three
  outgoing links in directions $j\ne i$ as pivots. Select the square
  $(x,j,i)$ for each. The [ordered faces are distinct](ChargeLimit/Bulk/Orientation.lean).
  The rank has first component $2j$ for $j<i$ and $2i+1$ for
  $i<j$, then the sum of the coordinates of $x$. Earlier axes
  come first, with wrap-around faces before interior faces. The other
  three edges on each selected square are tree edges, root edges or
  [strictly later pivots](ChargeLimit/Bulk/Rank.lean). This includes
  the periodic boundary. Integrating successively gives
  [exactly $3(16V-1)$ one-link Gaussian factors](ChargeLimit/Bulk/Independent.lean).
  Bound all cutoff factors by a common constant and discard the
  remaining nonnegative energy terms. The [pure bound](ChargeLimit/Bulk/Upper.lean) is
  \[
     Z_W\ \le\ e^{96\beta V} B^V r^{144V-9}.
  \]

The surplus powers $3$ and $-9$ are independent of $V$. They produce
the two explicit logarithmic errors and the factor $\beta^6$.
The argument uses no positive comparison mass or reference vector
determinant. [Action localization](ACTION.md) uses the result to
control a part of the normalized signed correlations.
