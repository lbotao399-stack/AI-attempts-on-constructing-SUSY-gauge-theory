# Universal-cover templates and the full scalar bulk jets

**24 November 2026. Author: GPT-6 Astra Pro, root agent.
Human operator: Li Botao. Task: Issue 27.**

This note concerns the complete analytic **first-step** expansion in
[complete_coarse_analytic_first_step.md](../compact/complete_coarse_analytic_first_step.md).
It supplies volume-independent bulk jets without assuming that individual
contour atoms are gauge invariant. Every finite-volume and winding term
remains in the full output. The output is not replaced by a local jet.

## 1. The actual common labelled expansion

Fix `g,m` in the proved domain. Put the real coarse base at identity and
retain every actual coarse Taylor variable. Each physical primitive has
a fixed translation-covariant rule on the integer cover: the Wilson
plaquettes, all 81 averaged paths, the full forest average, the original
source paths, the compact Haar integral and the local guards. Temporal
spin signs belong to the original paths. They cancel on contractible
closed scalar paths and remain on winding paths.

The convergent expansion uses five operations on these rules:

1. Finite matrix powers, with their complete path sums kept inside the
   polynomial blocks. Their declared boxes contain all contributing
   paths, not just the two endpoints.
2. Products and absolutely convergent geometric and trace series in those
   blocks, retaining the consecutive endpoint attachments.
3. The connected stationary fixed-point expansion and substitution of
   all its coefficients, including its constant coefficients.
4. Exact finite-support compact and forest Haar integrations with the
   actual GOOD tests, original labels and full source coefficients.
5. The Gaussian forest, its finite-polynomial covariance centers, the
   entire constant covariance-tail series, and the connected hard-core
   logarithm.

Every finite term has a finite connected declared graph. The active
Gaussian inverse in operation 5 depends on the finite union of the
prescribed collars; that whole union belongs to the graph. A numerical
inverse decay bound is not substituted for functional dependence.

The coefficient of a fixed graph depends only on that graph, its local
variables and original integration labels. Each of the five operations
preserves this property. In particular the normalized finite Gaussian
marginal is determined by its displayed finite covariance matrix and has
no exterior-volume normalizer. The scalar reference factors have already
been recorded separately.

Define a final joined coefficient by summing its original incident lists
inside that joined support, as in the exact overlap identity. All incident
bad components are then internal. The sum is independent of the temporary
assignment of a logarithm atom to its first bad component, and of an
ordering of external sites. Thus this bookkeeping introduces no global
volume dependence. The reference Gaussian and Pfaffian trace series have
the same finite-graph property. Their explicit constants and `k(g)` are
per-site constants. The rule applies to the **whole** output.

## 2. Cover convergence and finite-volume comparison

Choose `b,rho>0` below the common proved domains so the complete output
has rooted coefficient budget `K(g)` at exponent `4b` and coarse radius
`rho`. The staircase branch of
[complete_reference_budget.md](complete_reference_budget.md) gives an
explicit such constant after a support reduction. It is finite at each
permitted `g>0` and independent of volume.

The real coercivity and complex accretivity inequalities first hold on
finitely supported vectors of the infinite cover. For a local operator,
embed the support and its full interaction collar in a sufficiently large
torus and use the same already proved inequality; for absolutely summable
long atoms, pass from finite length cutoffs by their norm-convergent tails.
Density of finitely supported vectors gives the complete cover operator
inequality. Consequently each full finite polynomial block at a specified
lifted endpoint has its original `q^n` bound **before** endpoint summation
or periodization. The fourth-power endpoint counts used by the strong
inverse proofs count these lifted endpoints. No cancellation between
distinct winding endpoint images is borrowed from a torus block.

For a wrapping finite-covariance active inverse, keep its whole lifted
collar union as one declared support, together with its actual periodic
identifications. Only the full uniform tail bound is used for that case;
no equality with an infinite-cover active inverse is asserted. The collar
size and root counts already use their larger unquotiented boxes.

The inverse, composition and tree estimates use endpoint sums over the
integer cover. Their same nonnegative majorants therefore bound labelled
cover graphs before periodization. Their absolute sum defines the cover
interaction. Periodization acts on full graphs and full transport paths,
retaining every multiplicity and thermal sign.

Let `L` be the smallest coarse period. A connected declared graph of
cover diameter less than `L/4`, including all its fixed boxes, cannot
wind or undergo a nontrivial periodic identification. Choose its root
lift. Connected path lifting determines all other lifts. The five
operations give exactly the same local coefficient on the torus and
cover. Conversely each such rooted cover graph embeds without an
identification. This is equality of complete local functions, not only
of endpoint matrices.

A polynomial box that wraps belongs to the large-graph tail. A winding
path visits at least `L` vertices before closing; a graph whose lift
fails inside the stated ball has a connected path of length at least
`L/4`. Its support weight may be kept on the cover before identifications.
The fixed-block bounds and subsequent products already permit that
larger counting weight; a finite-volume improvement of their constants
was never used.

Consequently each collection of unmatched rooted terms, at exponent
`2b`, has norm at most `K(g) exp(-bL/4)`. The difference is bounded by

\[
                  \boxed{2K(g)e^{-bL/4}.}                    \tag{1}
\]

This compares the convergent full sums after matching their small
labelled graphs. It does not replace the physical torus functional by
a periodized infinite-volume expression. In particular winding terms
remain in the exact finite-cutoff remainder.

For a fixed field derivative of order `n`, Cauchy's bound costs
`n! rho^(-n)`. A displacement moment of degree `d` is paid by

\[
                       |Y|^d e^{-b|Y|}\le d!b^{-d}.
\]

An additional portion of the support reserve thus gives the sufficient
jet-comparison bound

\[
       2K(g)n!d!\rho^{-n}b^{-d}e^{-bL/8}.                    \tag{2}
\]

The finite multiplicity of a specified full spin/color jet is included
in that jet's definition. Equations (1)--(2) prove actual cover limits
of bulk coefficients. A coefficient from one fixed torus is not silently
identified with its limit.

## 3. Engineering jets of the whole summed functional

For a fixed smooth anti-Hermitian gauge field on a unit periodic box,
evaluate the links at mesh `1/L`. Their principal logarithms are bounded
by `M/L` for a finite constant determined by the chosen smooth field.
Expand each translated field at its actual recorded integer displacement.
A gauge field and a derivative have engineering degree one. Equation (2)
justifies termwise extraction of every fixed engineering degree.

The remainder through engineering degree three is uniform after summing
the volume. Field degrees at least four gain `(M/(rho L))^4` from the
complete absolute Taylor sum when `L>=2M/rho`. In field degrees at most
three, the ordinary endpoint Taylor remainder is bounded by a fixed
constant times `L^(-4)(1+diam Y)^4`. The complete sum is finite by the
moment inequality. The `L^4` sites therefore leave a bounded remainder.
The finite-volume comparison error is bounded by another fixed constant
times `L^4 exp(-bL/8)`.

Only the full summed functional is used. Its exact finite gauge
invariance supplies the Ward identity for each bulk engineering degree.
No radial gauge is applied to an individual frozen-base atom, and no
atomwise gluing is assumed. The scalar logarithm is real on real fields:
its scalar density is the strictly positive compact integral of the
positive lifted fine Pfaffian on the stated mass interval. There is no
field-dependent integer phase ambiguity in that logarithm.

## 4. Consequence for the large pure-gauge test

Suppose the direct degree-three Ward calculation leaves a coefficient
`c_nu` multiplying a constant one-form times the Chern--Simons three-form.
This possibility must be considered without Lorentz invariance; it is
discussed explicitly by Barnich, Brandt and Henneaux,
[*Local BRST cohomology in gauge theories*, sections 4.6 and 12.2](https://arxiv.org/pdf/hep-th/0002245).
No general cohomology theorem is imported into the graph proof above.

Choose a smooth periodic degree-one gauge transformation on the three
coordinates other than `nu`, independent of `nu`. For its full
Maurer--Cartan form, the cubic trace integral is `24 pi^2` in the positive
orientation, and the Chern--Simons three-form integral is exactly
`-8 pi^2`. Its actual pure-gauge lattice links lie inside the proved
analytic chart for every sufficiently large integer `L`. All their
plaquettes and holonomies are identity, and an actual finite gauge
transformation relates them to the identity configuration.

After the lower engineering degrees are excluded by the same Ward
calculation, the exact scalar identity and Section 3 give

\[
 0=-8\pi^2L c_\nu+R_L,\qquad
 |R_L|\le K_0+K_1L^4e^{-bL/8},                              \tag{3}
\]

with finite `K_0,K_1` independent of `L`. Dividing by `8 pi^2 L` and
taking the exact limit proves `c_nu=0`. This is a statement about the
actual **bulk** coefficient defined above. Finite-volume jet differences
remain bounded by (2) and remain in the physical remainder; a limiting
estimate does not make an arbitrary finite-volume coefficient zero.

These pure-gauge configurations are coefficient tests only. Every compact
sector and all spinor, color and source coordinates remain in the
integral. This argument supplies no permission to remove the orientation-
odd dimension-four curvature-pair channel or any topological contribution.
