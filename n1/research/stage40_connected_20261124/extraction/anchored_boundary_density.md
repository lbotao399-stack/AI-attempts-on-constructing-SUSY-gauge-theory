# Complete analytic boundary density and its exact collar cost

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
extraction agent. Actual first Wilson block, all compact fine fields.**

This theorem strengthens the logarithm estimate in
[`connected_boundary_insertion.md`](../../stage40_20261124/extraction/connected_boundary_insertion.md).
It proves an exponential estimate in a precisely specified anchored
coefficient norm, rather than inferring a translation-summed polymer norm
from a scalar exponential. It retains every original Majorana source and
every induced retained degree. The final section states the remaining
normalized gauge-integration requirement.

## 1. The coefficient algebra and all support labels

Use the complete canonical Taylor/Grassmann coefficient norm of the
previous boundary theorem. Its retained field radius is two. Every
original source radius is positive and included in its actual analytic
source bound. The coefficient of each monomial is its scalar coefficient
in the fixed complete coordinate ordering. Absolute values are summed
over all monomials. The norm also takes the prescribed compact supremum
over independent forest variables and fixed root frames.

This norm is submultiplicative: multiplication distributes over complete
monomials, and the triangle inequality bounds each collected coefficient
by its uncollected absolute sum. A repeated odd coordinate makes a term
zero; it does not increase that sum. The Taylor radii and the exterior
radii multiply exactly. Thus the statement includes every source contact
and saturation coefficient, with no determinant standing in for their
coefficient norm.

Let `D` be a set of whole coarse cells and `J` its one-cell collar from
the compact cut theorem. Write `J_fine` for the set of fine sites in those
collar cells. The numbers of sites satisfy

\[
 |J_{\rm fine}|=81|J|\le6561|D|.                              \tag{1}
\]

This factor is necessary: the inverse and boundary norms in the previous
theorem are rooted on fine sites, while the compact suppression exponent
counts coarse cells.

Write the actual complete relative logarithm in equation (9) of that
theorem as its established connected-support series

\[
 \sum_Y b_Y.
                                                               \tag{2}
\]

Every `Y` is a finite connected fine support and contains a crossing
hopping, hence intersects `J_fine`. Its coefficient polynomial includes
the full scalar Pfaffian value, retained quadratic, original mixed term,
and original source contact. At the old positive analytic radius and
support exponent, the proved rooted bound is

\[
 \sup_x\sum_{Y\ni x}e^{a|Y|}\|b_Y\|\le B,                    \tag{3}
\]

where, using precisely the constants of the earlier theorem,

\[
\begin{aligned}
 B={}&2304(\Lambda_{\rm root}+\Lambda_{\rm row})\\
 &+4608(3\Lambda_{\rm row}^{\,2}
                 +2\Lambda_{\rm row}\Lambda_{\rm root})
       \left(6\cdot216^2+2\sqrt3\,216N_\eta+\frac12N_\eta^2\right).
\end{aligned}                                                   \tag{4}
\]

All constants are independent of volume, defect geometry and real compact
fine configuration. A smaller support exponent or smaller analytic radii
preserve (3). Nothing here requires `B` to be small.

## 2. The full exponential with its support retained

Every atom in (2) touches the collar. Sum (3) over that collar to obtain

\[
 \sum_Y e^{a|Y|}\|b_Y\|
 \le |J_{\rm fine}|B.                                         \tag{5}
\]

Expand the exact relative density, keeping the union of all original
support labels on each product:

\[
 \exp\!\left(\sum_Yb_Y\right)
 =\sum_{k=0}^{\infty}\frac1{k!}
       \sum_{Y_1,\ldots,Y_k}b_{Y_1}\cdots b_{Y_k}.             \tag{6}
\]

The `k=0` term is the scalar identity. The even coefficient algebra is
commutative, and the analytic coefficient sums converge absolutely by (5).
There is no finite-degree truncation in (6); nilpotency only terminates
each fixed finite Grassmann sector automatically.

Attach `J_fine` itself to each declared support in (6). Since each atom
touches it, the union is connected whenever `J_fine` is connected. The
inequality

\[
 e^{a|J_{\rm fine}\cup Y_1\cup\cdots\cup Y_k|}
 \le e^{a|J_{\rm fine}|}\prod_{i=1}^k e^{a|Y_i|}

\]

and submultiplicativity give the complete anchored estimate

\[
 \boxed{
 \sum_{\text{all labelled products in (6)}}
  \frac{e^{a|J_{\rm fine}\cup\bigcup_iY_i|}}{k!}
        \|b_{Y_1}\cdots b_{Y_k}\|
 \le e^{(a+B)|J_{\rm fine}|}
 \le e^{6561(a+B)|D|}.}                                      \tag{7}
\]

Collecting products with the same support or monomial can only reduce
this bound. Thus (7) is an actual coefficient/support estimate for the
entire relative density. It applies to arbitrary compact bad fields; no
Taylor expansion in their large real logarithms is made.

For disconnected `J_fine`, (7) still holds with the same exact series,
but its support need not be connected. This distinction matters. Grouping
the series by the overlap components of its labelled atoms gives an exact
hypergraph representation. It does not justify declaring all disconnected
defect sets to be one polymer or discarding correlations of their gauge
expectations.

## 3. A positive scalar comparison with every source retained

At a fixed real compact center, separate the complete positive scalar
relative Pfaffian `r` from the logarithm. Subtract the scalar constant
separately in each labelled atom `b_Y`; their summed value is `log r`.
Retain every nonconstant scalar Taylor coefficient and the complete
quadratic Grassmann part. This operation decreases each labelled absolute
coefficient sum separately, so the same rooted bound (3) applies to the
remaining series. Accordingly,

\[
 \boxed{\|\text{complete relative density}\|_{\rm anchored,a}
      \le r\,e^{(a+B)|J_{\rm fine}|}.}                       \tag{8}
\]

The factor `r` is the actual scalar density at the chosen real center.
It has not been replaced by its supremum or divided by a physical retained
Pfaffian. The analytic coefficients in (8) include the scalar density
variation and all source coefficients.

Let any positive scalar measure integrate those real centers and all
independent forest variables. Taking the same support-labelled coefficient
integral in (8), the triangle inequality gives

\[
 \boxed{\left\|\int\text{complete relative density}\,d\mu
        \right\|_{\rm anchored,a}
 \le e^{(a+B)|J_{\rm fine}|}\int r\,d\mu.}                  \tag{9}
\]

The scalar measure may be coupled and need not be a product. Equation (9)
is a norm bound, not a statement that its expectation preserves functional
dependence only on the original labels. In particular it cannot turn a
coupled normalized expectation into independent factors. Any parameters
of that measure on which the desired coefficients depend must remain
inside the differentiated integral; (9) alone does not differentiate the
measure or its normalizer.

For the complete scalar compact mixed-region bound of
[`nonlinear_cut_partition.md`](../../stage40_20261124/compact/nonlinear_cut_partition.md),
the deterministic marked insertion therefore costs at most the explicit
additional factor `exp(6561(a+B)|D|)` whenever the scalar comparison uses
the identical cut-relative density and its positive scalar normalization.
This is the full analytic marked cost, rather than only the earlier
real-domain retained-Gaussian estimate. The compact suppression can absorb
this fixed finite cost by reducing its already explicit positive coupling
threshold.

The cut reference source polynomial must remain in the subsequent
integral wherever it depends on the gauge variables. Equations (8)–(9)
bound its complete relative insertion; they do not replace that reference
polynomial by its scalar coefficient.

## 4. Every coordinate derivative and an actual positive-measure bound

Let `s` be a common positive component radius from the boundary inverse
theorem. At a fixed real compact center, take all ordered derivatives of
total order `n` with respect to its complete relative link coordinates.
For a Taylor monomial of degree `n`, summing those ordered derivatives
gives `n!` times its absolute coefficient. Hence (8), at the center,
implies the fully summed derivative bound

\[
 \boxed{
 \sum_{i_1,\ldots,i_n}
 \|\partial_{u_{i_1}}\cdots\partial_{u_{i_n}}
          (\text{complete relative density})\|_{\rm anchored,a}
 \le n!\,s^{-n}\,r\,e^{(a+B)|J_{\rm fine}|}.}                \tag{10}
\]

The derivatives in (10) are evaluated at the real Taylor center. Their
norm retains the entire Grassmann/source polynomial and every support
label; it is not the Taylor norm of the differentiated function on the
original radius. Such a latter assertion would require a radius loss.
The derivative indices run over every scalar link coordinate, including
all three color directions. This sum has no exterior-volume factor.
For the GOOD coordinates `u=g phi`, the right side is multiplied by
`g^n`. It is a derivative of the complete coefficient polynomial, not
only of its scalar or retained quadratic part.

For a probability measure on real compact centers, the scalar fine
Pfaffian ratio obeys the independent cut bound

\[
 25920^{-486|J|}\le r\le25920^{486|J|}.

\]

Thus the norm in `L^p` of the left side of (10), for every finite `p>=1`,
is at most

\[
 n!\,s^{-n}e^{(a+B)|J_{\rm fine}|}
 \left(25920^{486|J|}\right)^{1-1/p}
 \left(\int r\,d\mu\right)^{1/p}.                            \tag{11}
\]

This follows from `r^p <= (sup r)^(p-1) r`. It applies in particular
to the coupled cut-GOOD scalar law; no independence or conditional mean
estimate is used. Multiplication by a nonnegative scalar insertion must
retain that insertion in the scalar integral. Its own derivatives require
their separate estimates.

If a derivative site is outside `J_fine`, its support label joins that
site to the collar. Reserving half of the exponent in (10) gives the
additional factor
`exp[-a dist(site,J_fine)/2]`. For several specified derivative sites,
the same argument, for a connected collar, uses the least size of a
connected support containing the collar and those sites. This is deterministic support decay; it does
not assert decay of the normalized gauge cumulant.

## 5. What has been supplied for the connected integration

The exact connected logarithm has now been exponentiated with all support
labels and coefficients controlled. On a connected defect collar it is
a connected anchored density with a finite cost per bad cell. It remains
necessary to combine different defect collars and the GOOD exterior by a
support-preserving connected integration. Its scalar denominator and all
source-dependent factors must be the original ones.

The accompanying multicut derivative theorem supplies explicit spatial
chains for the complete Majorana coupling between such collars. The
remaining gauge expectation of their products is not assumed to inherit
those chains merely from positivity. The estimate proved here is an input
to that remaining step; it is not itself the full C13 conclusion.
