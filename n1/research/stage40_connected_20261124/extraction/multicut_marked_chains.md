# Exact multicut Majorana chains with all marked coefficients

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
extraction agent. Actual first Wilson block on its complete mass interval.**

This theorem controls the deterministic Majorana coupling of arbitrarily
many separated compact defect regions. It supplies complete cyclic and
open chains before their remaining gauge expectation. It uses the actual
fine operator, every retained coordinate, and every original source.

The input is the complete connected inverse construction and explicit
constants in
[`connected_boundary_insertion.md`](../../stage40_20261124/extraction/connected_boundary_insertion.md).
The scalar cut normalizations are those in
[`positive_cut_decomposition.md`](../../stage40_20261124/compact/positive_cut_decomposition.md).
The notation below is fixed before its first use.

## 1. A common cut interpolation without a small perturbation assumption

Take disjoint unions of whole cells `D_1,...,D_m`, with no fine edge
joining two different such regions. Regions that touch may first be
grouped. Cut all hoppings from each `D_i` to their common complement,
and retain every diagonal term, internal hopping and forest average.
Call the resulting complete fine matrix `L_cut`. All fine coordinates
are still present. Let `A_i` be the complete forward/backward hopping
matrix restored at the boundary of `D_i`. No hopping belongs to two
different `A_i`.

Use the independent real interpolation parameters in

\[
 L(t)=L_{\rm cut}+\sum_{i=1}^m t_i A_i,
 \qquad 0\le t_i\le1,
 \qquad G(t)=L(t)^{-1},
 \qquad |m_{\rm bare}|\le1/2592.                              \tag{1}
\]

The subscript on the bare mass only distinguishes it from the number of
regions in this note. Every crossing Hermitian hopping energy is the
convex combination of its complete covariant difference energy and its
positive endpoint diagonal. Internal forest edges are unchanged. Thus
the original cell inequality gives

\[
 \operatorname{Re}L(t)\ge\frac1{2592}\mathbf1                 \tag{2}
\]

for every interpolation parameter and every real compact fine field.
The same common complex-radius argument as in the input theorem gives
`Re L(t)>=1/5184`. All connected inverse coefficient bounds hold uniformly
over the whole cube (1). The matrices `A_i G` need not have norm less
than one, and no Neumann expansion in restored hoppings is used.

Let `K_i` be the set of fine endpoints of the hoppings in `A_i`. It is
contained in the fine sites of the coarse collar `J_i`, so

\[
 |K_i|\le81|J_i|\le6561|D_i|.                                \tag{3}
\]

Choose a positive support exponent `a` such that the previously proved
inverse and source bounds hold at exponent `2a`. Denote the same complete
scalar-entry inverse row and column bound by `Lambda_row`. Each `A_i`
has scalar-entry row, column and rooted bound at most 4608 at that
exponent. The forest maps `Q,Q^dagger` have bounds 216. The original
complete analytic source map `F` has its actual row and column bound
`N_eta`, with all original positive source radii included. It is
independent of the auxiliary cut parameters, as is `Q`.

Distances below are nearest-neighbor fine-graph distances between the
sets `K_i`. They include all periodic spatial identifications. The
antiperiodic temporal sign remains in the original hopping matrix.

## 2. Every mixed derivative, with its full sign and scalar value

At fixed gauge variables the logarithm of the complete fine-integrated
density is the scalar fine Pfaffian logarithm plus

\[
 -\frac32\chi^TC\chi
 +\frac32\chi^TCQG(t)Q^\dagger\chi
 +\sqrt3\,\eta^TFG(t)Q^\dagger\chi
 -\frac12\eta^TFG(t)C^{-1}F^T\eta.                            \tag{4}
\]

The scalar prefactor independent of `t` is unchanged. In particular all
source contacts are included before any differentiation. For `n` distinct
labels, relabel them `1,...,n` only for the following displayed formulas.
Repeated differentiation of `L G=1` gives the exact identity

\[
 \boxed{
 \partial_{t_1}\cdots\partial_{t_n}G(t)
 =(-1)^n\sum_{\sigma\in S_n}
 G A_{\sigma(1)}G\cdots A_{\sigma(n)}G.}                      \tag{5}
\]

Here `S_n` is the set of all permutations of these `n` labels, and every
factor `G` is evaluated at the same full interpolation (1). Induction
proves (5): the next derivative inserts the new hopping between each
successive pair of factors, producing every new ordering once.

The positive fine Pfaffian fixes its continuous logarithm on the real
cube. Its complete mixed derivative is

\[
 \boxed{
 \partial_{t_1}\cdots\partial_{t_n}\log\frac{\operatorname{Pf}(CL(t))}
                                                   {\operatorname{Pf}C}
 =\frac{(-1)^{n-1}}2
 \sum_{\sigma\in S_{\{2,\ldots,n\}}}
 \operatorname{Tr}
 [G A_1G A_{\sigma(2)}\cdots G A_{\sigma(n)}].}               \tag{6}
\]

At `n=1` the sum has the single term `Tr(G A_1)/2`. Formula (6)
follows by applying (5) to that first derivative. Cyclicity accounts for
the `(n-1)!` orders; no additional factorial multiplies the displayed
sum. The trace includes every site, spinor and color coordinate.

For each ordering in (5), substitute its **entire matrix chain** in
the three `G` positions in (4). Thus the remaining part of the mixed
logarithm derivative is exactly `(-1)^n` times the sum of

\[
\begin{aligned}
 &\frac32\chi^TCQG A_{\sigma(1)}G\cdots A_{\sigma(n)}GQ^\dagger\chi\\
 &\quad+\sqrt3\,\eta^TFG A_{\sigma(1)}G\cdots A_{\sigma(n)}GQ^\dagger\chi\\
 &\quad-\frac12\eta^TFG A_{\sigma(1)}G\cdots A_{\sigma(n)}GC^{-1}F^T\eta.
\end{aligned}                                                   \tag{7}
\]

Equations (6)–(7) are the complete result. In particular an original
source contact is not inferred from a retained-only calculation.

## 3. Spatial chains in the complete coefficient norm

Every inverse atom joins its actual two endpoints by its full connected
background support. For an inverse factor between `K_i` and `K_j`,
reserving half of its input exponent gives

\[
 \|G(K_i,K_j)\|_{\rm row/column,\,a}
 \le\Lambda_{\rm row}
          e^{-a\operatorname{dist}(K_i,K_j)}.                 \tag{8}
\]

This notation specifies the sums over the displayed endpoint sets in
the complete matrix; it does not replace the inverse or its physical
fields. To prove (8), each summand satisfies
`|Y|>=dist(K_i,K_j)`, so its coefficient weight at exponent `a` is
bounded by its weight at `2a` times the stated exponential. The
original connected support remains attached to each coefficient.

At retained radius two, the sum of the three external coefficient
budgets in (7) is the explicit number

\[
 M=6\cdot216^2+2\sqrt3\,216N_\eta+\frac12N_\eta^2.           \tag{9}
\]

For the following bound, choose any one of the labelled endpoint sets
as the initial summation anchor. Its complete hopping coefficient sum
is at most `4608 |K_i|`. Successive row or column sums bound every other
factor. In an open chain the two directions are summed away from this
anchor; in a closed chain use cyclicity to start there. Consequently,
the total coefficient/support norm of the complete mixed logarithm
derivative at exponent `a` is at most

\[
\begin{aligned}
 \min_i|K_i|\Bigg\{&
 \frac{(4608\Lambda_{\rm row})^n}{2}
 \sum_{\sigma\in S_{\{2,\ldots,n\}}}
    \prod_{k=1}^{n}
        e^{-a\operatorname{dist}(K_{\sigma(k)},K_{\sigma(k+1)})}\\
 &+M\,4608^n\Lambda_{\rm row}^{n+1}
 \sum_{\sigma\in S_n}
    \prod_{k=1}^{n-1}
        e^{-a\operatorname{dist}(K_{\sigma(k)},K_{\sigma(k+1)})}
 \Bigg\}.                                                     \tag{10}
\end{aligned}
\]

In the first line `sigma(1)=sigma(n+1)=1`; the displayed cycle sum is
independent of which label is chosen first. An empty product is one.
The minimum in front is permitted because any fixed hopping can serve
as the anchor in every term. If one boundary is empty, the mixed
derivative is zero and this case needs no convention for its distance.

The norm in (10) is the sum over all connected support labels of their
complete canonical Taylor/Grassmann norms, weighted by `exp(a|Y|)`.
It includes the finite scalar value, all original source monomials and
all retained/source endpoint sums. Every support intersects all `K_i`.
There is no omitted exterior-volume factor.

Keeping the actual ordering sums is useful. Bounding them by a factorial
and then replacing the same paths by arbitrary trees would pay two
independent combinatorial counts for the same chains. Formula (10)
retains each ordering exactly once.

For two regions at distance `r`, (10) specializes to the concrete bound

\[
 \boxed{
 \min(|K_1|,|K_2|)
 \left[
  \frac{(4608\Lambda_{\rm row})^2}{2}e^{-2ar}
  +2M\,4608^2\Lambda_{\rm row}^3e^{-ar}
 \right].}                                                   \tag{11}
\]

This holds uniformly for arbitrary real rough fields and every cut
parameter. It is not a covariance estimate under a gauge measure.

## 4. Exact connected differences between restored boundaries

For a nonempty set of boundary labels `S`, let the other cut parameters
be fixed at any values in `[0,1]`. Take the alternating difference of the
complete logarithm over all choices of the parameters in `S` at zero
or one. The multivariate fundamental theorem of calculus gives exactly

\[
 \boxed{
 \sum_{T\subseteq S}(-1)^{|S|-|T|}
       \log\rho(t_i=1\ (i\in T),\ t_i=0\ (i\in S\setminus T))
 =\int_{[0,1]^S}\partial_S\log\rho(t)\prod_{i\in S}dt_i.}    \tag{12}
\]

All displayed densities in (12) are the complete fine-integrated
Grassmann densities, with the same original scalar normalization and
the same physical source coordinates. Their logarithms are defined by
their positive scalar coefficients and their full finite nilpotent
parts. Equations (6)–(10) bound (12) with the identical constants.

For the common fully cut base, summing (12) over all nonempty subsets
of `{1,...,m}` reconstructs exactly the full logarithm difference between
all boundaries restored and all boundaries cut. This is Boolean
inclusion–exclusion, before any gauge integral. Exponentiating its exact
sum reconstructs the entire relative density and every generated degree.
The nonperturbative anchored bound for that exponential is proved in
[`anchored_boundary_density.md`](anchored_boundary_density.md).

The common cut base still contains its exact complement geometry.
Interactions defined by (12) for one cut family must not silently be
identified with the corresponding expression for a different cut family.
Their complete connected support atoms record that background dependence.

## 5. Interface with the remaining compact connected expansion

These formulas settle the deterministic fine-Pfaffian and full-source
part of an interaction between any number of compact rough regions.
They require neither small hopping norm nor a Hessian gap for a gauge
action conditioned on arbitrary rough fields. The original fine
Majorana gap is sufficient.

The GOOD exterior gauge measure remains coupled. Its expectation of
products in (6)–(7) must still be integrated with a support-preserving
connected estimate and its actual scalar normalizer. Equation (12)
does not commute the logarithm through that expectation. The complete
cut reference source polynomial also remains inside it.

The scalar compact and weighted GOOD covariance lanes may use (11) for
their two-defect bridge; an all-order cluster construction may use the
ordered chain sum (10). Proving that construction at the common marked
norm is the remaining step, rather than a hypothesis supplied by this
deterministic theorem.
