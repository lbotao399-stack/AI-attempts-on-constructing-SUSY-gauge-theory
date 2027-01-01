# Exact tree coordinates and their conditional measure

[Relative gauge](FOREST.md) · [Conditional sources](PUSHDOWN.md) · [Other retained fields](REDUCTION.md) · [Integrated limit](INTEGRATED.md) · [Concentration](LAPLACE.md) · [Extrema](OPTIMUM.md) · [Verification](VERIFY.md)

Write $s_x=2x+1$ componentwise and let $U$ be a field of SU(2)
matrices on all positive links of the doubled periodic lattice. Its
coarse field $V$ consists of the products on the straight two-link
paths from $s_x$ to $s_{x+\hat\mu}$. Use probability Haar measure on
each link. The following identities hold for every positive period,
including period one.

## A change of variables with a continuous inverse

The [cell tree](ChargeLimit/TreeHaarBranch.lean) reaches the bit
vectors $b\in\{0,1\}^4$ in increasing direction order starting at
$s_x$. Its last edge on the way to each nonzero $b$ is indexed by
that child. All four first halves of the straight paths are tree
edges. The last halves cross cell boundaries and are disjoint from
the tree. The [count](ChargeLimit/TreeHaarCount.lean) per cell is

| Coordinates | Number | Recovery on the tree slice |
| --- | ---: | --- |
| Coarse links $V$ | 4 | Last halves are $V$ |
| Free links $F$ | 45 | Other non-tree edges carry $F$ |
| Nonroot vertex matrices $G$ | 15 | Tree edges are set to one before undoing the gauge |

For the direct map, multiply along the unique tree paths to obtain
$G$, extended to one at every root. Transform $U$ by this site gauge
and read off $F$ on the free edges. The inverse map takes
`fill V F`, the field in the last column, and applies the inverse
site gauge. The [two inverse identities](ChargeLimit/TreeHaarUndo.lean)
and [continuity in both directions](ChargeLimit/TreeHaarLaw.lean)
give a homeomorphism of the full compact spaces.

The same two maps preserve probability measures,

\[
  dU = dV\,dF\,dG .
\]

Here is the independence argument. The free entries after gauge
fixing are two-sided translates by functions of the tree links.
They can be resampled while keeping the coarse products fixed.
This gives the [joint law of $V,F$](ChargeLimit/TreeHaarChart.lean).
Applying the inverse of an independent anchored Haar gauge to $U$
preserves its law by left and right translation. It leaves $V,F$
fixed and right-multiplies the old $G$ by a fresh product of Haar
matrices. This proves `encode_law` and `decode_law` without a
coordinate Jacobian computation.

## Conditional identities at every coarse field

At a prescribed $V$, filling the last half of each pair in an
independent fine field leaves its tree transport and its reduced
free entries unchanged. The [pointwise inverse](ChargeLimit/TreeHaarFiber.lean)
then identifies the whole conditional measure with the image of
$dF\,dG$ under the inverse map at $V$. The first-half conditional
measure is identical by `Push.one_law`. These are equalities at
each $V$, including points of zero Wilson density.

For a mark $O$ with bounded measurable complex coefficients and a
complex linear functional $\phi$, [`full_mean` and `fixed_mean`](ChargeLimit/TreeHaarMean.lean)
give

\[
  \phi(\operatorname{mean}O(V)) =
    \int\phi(O(G^{-1}\!\cdot\operatorname{fill}(V,F)))\,dF\,dG.
\]

If $O(\operatorname{reduce}(U))=O(U)$, this reduces exactly to
$\int\phi(O(\operatorname{fill}(V,F)))\,dF$. This condition follows
from invariance under all site gauges fixing the roots. It also
implies that invariance by uniqueness of the tree slice.

[`TreeHaarMark`](ChargeLimit/TreeHaarMark.lean) propagates the
condition to the density-weighted, Gaussian-weighted and
force-loaded marks for both endpoint variations. The theorem for
the loaded integral assumes the smooth density used in the
differentiation theorem. The actual centered response is invariant.
The numerator formula only needs tameness of the *weighted*
Grassmann polynomial and invariance of the insertion. No factor is
divided by the fixed-background Berezin integral.

## Scalar marginal and signed observables

Define the scalar density
\[
  D_{\beta,c}(V) =
  \int W_{\beta,c}(\operatorname{fill}(V,F))\,dF .
\]

For every paper cutoff it is continuous and nonnegative.
[`positive` and `upper`](ChargeLimit/TreeHaarDensity.lean) give

\[
  0\le D_{\beta,c}(V)\le\max_{U\mapsto V}W_{\beta,c}(U),
  \qquad
  D_{\beta,c}(V)>0\ \Longleftrightarrow\
    \max_{U\mapsto V}W_{\beta,c}(U)>0 .
\]

The reverse implication uses full support of product Haar measure
on an open neighborhood of a maximizing free field. Nonzero density
implies regularity of $V$. [`invariant`](ChargeLimit/TreeHaarGauge.lean)
proves full coarse gauge invariance pointwise by extending the coarse
gauge constantly over each cell and translating the free links.

For every tame coarse Grassmann mark $B(V)$ the exact
[paper integral](ChargeLimit/TreeHaarCoarse.lean) is
\[
 \int D_{\beta,c}(V)\,
   \operatorname{Berezin}\!\left(
       \operatorname{Gaussian}(C D_{\mathrm{ov}}(V)) B(V)\right)\, dV
\]
with the opposite antiperiodic cut. At $B=1$ its nonvanishing
follows from the original finite denominator theorem. The Berezin
factor remains signed. General fine marks must stay under the free
link integral unless their dependence on these links has separately
been eliminated. The formulas give no uniform lower bound on a
normalized signed denominator.
