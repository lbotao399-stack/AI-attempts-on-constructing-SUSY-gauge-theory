# Fixed-period integration with a variable set of read coordinates

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We work on one step of the original
massless adjoint overlap construction. The purpose is to sum
absolute estimates on different read sets of a single physical
Gaussian before making any count of the positions of these sets.
In particular we estimate all struck ratio factors, the held
density score and the distinct remote tests on this same law.

At fixed outer data in the reverse integration keep the forest,
the actual Gram and own-window covariance, predictor, tags and
frozen links fixed. Write $r=b(x)$, $y=x+O_L(1)$,
$S=S_y$ in [Integration §1](../overlap_adjoint_20261205/overlap_order_integration_dec26.md).
Constants may depend on the fixed step type $L$, derivative
order $R$, direction weight order and fixed cover exponents.
Use the positive covariance bounds and the true deformed
chart on the selected smooth germ. Exceptional output uses
just values. This estimate does not identify two histories
having different predictors, selected covariance or fitted
arguments.

## 1. A positive comparison shared by all the reads

The real comparison at this outer value is the centered
Gaussian $\mu$ with covariance $\Sigma=y C/\operatorname{Re}\beta$
on **all** active physical scalar coordinates. It has spectral
upper bound $s^2$ independent of period and a positive floor
at fixed step type. A read set $I$ uses the marginal, with
covariance $\Sigma[I,I]$. Do the exact unused-coordinate
integration in each term before taking absolute values.
By [Spin Gaussian (3)](../overlap_adjoint_20261205/overlap_spin_gaussian_dec25.md)
the absolute complex density costs at most
\[
      \exp(9|I|/(1+\log y)^{60})
\]
relative to this marginal. Return the held physical arguments
to their original real coordinates **after** any smooth
differentiation. Now every positive integral on $I$ equals
the integral of the pulled-back majorant on $\mu$. This last
change of dimension has cost one, regardless of the overlap
of the read sets. Paying the complex factor on the full
period before projecting would lose this property.

For a precise summation statement fix a root and group entries
of connected cover size at most $m$, $m\ge1$. One may take
dyadic size bands. Use the full enlarged cover, including
decision halos, and fine units for its radius $C_L(1+r)$.
For the conversion from path lengths and slots see
[Components (2)](../overlap_adjoint_20261205/overlap_occupied_components_dec24.md).
Take each term with its own read set including all rare
representatives, so $|I|\le C_L(1+r)^4m$. A scalar belongs
to a physical link site with a bounded number of scalars per
site. A link test on the norm of its three colors can use
one of the three scalar events with threshold divided by
$\sqrt3$.

Let $A_i(Z)$ bound the residual coefficients after separating
the density, Gaussian ratios, a polynomial of fixed degree,
and the necessary rare events. Use absolute values after any
required signed regrouping on the same arguments. Suppose for
each fixed **set of selected ratio labels** the remaining
coefficients have pointwise sum at most $A$ on the common
real variables, in the above size band. This condition only
concerns the residual weights. In particular $A=1$ works for
a split into mutually exclusive decisions with unit weights
or a nonnegative partition of unity. One may also use a
fixed deterministic bound for a sum of occurrence weights.
When the same finite number of marked directions can fall on
different factors, use the corresponding derivative bounds
in this condition, after reserving the fixed size polynomial.
No small probability is required of the set selecting $I$.
We demand complete reads, so all these functions on the full
variables are actual pullbacks. No rule allowing a coordinate
to be read without registering it is implicit here.

## 2. A uniform estimate over connected read sets

Suppose the sum requires $q$ distinct physical scalar coordinates
with $|Z_i|\ge c_L S$. They can be chosen from the data.
The other Gaussian factors, apart from ratios, have a common
polynomial majorant
\[
      P(m,1+r,S)(1+\|Z_I\|)^D
\]
of fixed degrees. Suppose all ordered ratios available to the
sum obey the endpoint estimate of §3 with mass $\rho_y$
smaller than any inverse power of $1+r$. A term can use each
ordered label at most once. Derivatives of total order at most
$R$ are allowed. A required nonempty ratio set is indicated
by $e=1$ and an unrestricted one by $e=0$.

**Estimate.** The sum of the absolute integrated contributions
is bounded by
\[
   C A P_1(m,1+r,S)\,\rho_y^e
             \exp\{\varepsilon_y m-c'_L q S^2\},
       \qquad \varepsilon_y\longrightarrow0 .                      \tag{1}
\]
Here $P_1$ has fixed degrees. The rate $\rho_y$ in a nonempty
factor can be enlarged by fixed powers of the slow parameters.
There is no term for the number of possible read sets, and
there is no loss of a factor of $r^{-4}$ in the rare exponent.
A repetition gives just one rare gain. In particular the
estimate permits a choice after seeing the values of the
eligible coordinates. There is no independence between a
ratio, its tests and the branching decision.

**Proof of the geometric and probabilistic parts.** Put
$B=\lceil(1+r)^2\rceil$. Partition the fine torus into boxes
of sides between $B$ and $2B$, using the whole circle for
a shorter side. A connected rooted $m$-cover is inside a
connected rooted union of at most $C_L(1+m/(1+r))$ boxes,
using adjacency that includes corners. Indeed tour a spanning
tree of the covering centers, of total length at most
$C_L m(1+r)$, and split the path into pieces of length $B$.
The $C_L(1+r)$ enlargement about each piece meets a bounded
number of boxes, also across a seam. Include a short initial
path from the root if necessary. The number of possible
unions is at most $\exp(C_L(1+m/(1+r)))$ by encoding a
tree tour with a bounded alphabet of steps. This enlarged
union is for the **estimate** only. It changes no compatibility
condition or coordinate marginal in the signed expansion.

In one such union let $J$ be all its active scalar coordinates,
$n=|J|\le C_L(1+r)^8(1+m/(1+r))$. For a specified $q$-set
of scalars the Gaussian determinant on those coordinates at
tilt $1/(4s^2)$ gives probability at most
$2^{q/2}\exp(-q c_L^2 S^2/(4s^2))$. This holds for any
principal submatrix, even with correlations. Taking the
union over the choices costs at most
\[
 \Pr(\text{at least }q)
   \le e^{-c q S^2}\exp(Cn e^{-cS^2}) .                            \tag{2}
\]
Indeed split the scalar exponential in half and sum the
remaining binomial expansion. This is where using $n$
proportional to the size rather than to its fourth power
matters.

For one union sum the nonnegative estimates on $\mu$ after
returning to the original coordinates. Keep just labels with
endpoints in $J$. For a fixed subset of those labels use
the bound $A$; all other choices of data in this subset
are paid **before** the common bound for that subset.
The event in (2) is necessary. By §3 the sum of the subset
bounds, with the differentiated ones included, costs at most
\[
  C\{\rho_y(1+n+\|Z_J\|^2)\}^{e}
             \exp(C_R\rho_y(n+\|Z_J\|^2)).                         \tag{3}
\]
Take Hölder powers $4,4,2$ on the event, exponential and all
polynomials. For late $y$ the determinant at $4C_R\rho_y$
costs $\exp(C'_R\rho_y n)$. Fixed Gaussian moments of the
norm cost only fixed powers of $1+n$, by the scalar moments
and the triangle inequality. Restore the complex multiplier
using the **original** bound on $|I|$. Summing over the
unions proves (1) with
\[
  \varepsilon_y=C_L\left[
   (1+r)^{-1}+\frac{(1+r)^4}{(1+\log y)^{60}}
           +(1+r)^8(\rho_y+e^{-c S^2})\right].
\]
The part of $n$ independent of $m$ costs a bounded multiplier
in the exponent. The proof first works on arbitrary finite
truncations and then on the countable nonnegative sums.

## 3. The ordered physical ratios with marks

We specify the input at the level of the original matrices,
so the pre-sum in (3) does not require an estimate for a
separate Gaussian on each possible endpoint list. Use the
[physical ordered labels](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/da017a51c23d800631a87904a14d685a1fd89f19/n1/research/dot_actual_ratio_geometric_guard_and_native_root_reads_20270101/Cold2/T12-actual-old-oneUsed-ratio-price-true-label-injection-and-endpoint-smallness.md)
of the selected Gram $G$, error $E=G C-1$ and linear
defect $w=G\bar a+j$ in Spin Gaussian (2). These use the
same active list and complete windows **before** restricting
to the endpoints. A quadratic label is a path with $n\ge1$
error factors and one terminal $G$ factor in this order,
with coefficient $-\beta(-E)^n G/(2y)$ entry by entry.
A linear label has coefficient $-\beta y^{-1/2}w_i$.
The $n$th matrix power here represents the list of all
intermediate indices. Diagonal endpoints have multiplicity
two. These descriptions also apply to a truncation.

Here are sufficient analytic inputs for (1). Use the actual
row and column exponential bounds of (10.25) and the
differentiated bounds in
[Integration §3](../overlap_adjoint_20261205/overlap_order_integration_dec26.md).
Concretely, on removing the fixed direction and size
polynomial from positive derivatives through $R$, use
common entry envelopes $E^*,G^*,w^*$ with absolute row
and column sums at a fixed positive rate bounded by
$C_L e^{-c_L r}, C_L, C_L t e^{-c_L r}$, respectively
(the last bound is per site). One may reduce the rate and
use smaller $c_L$ to absorb any fixed powers of lengths
and $S$, since $\log S=o(r)$. The direction weights
transfer through an ordered path by
$1+d(o,j)\le(1+d(o,i))(1+d(i,j))$. At fixed order only
a polynomial of its total intervening length is spent.
These hypotheses refer to genuine derivatives of the
local windows on the smooth branch, never to a derivative
of a reachability test.

For each ordered label choose $b_\gamma$ using the product
of these entry bounds, including absolute coupling factors.
Include the fixed cover charge of its node neighborhoods
and a fixed reduced exponential of the path length if
needed. Thus after increasing constants each exponent
$u_\gamma$ obeys
\[
 |u_\gamma|\le b_\gamma P_\gamma,\qquad
 |\partial^J u_\gamma|\le P_2(m,1+r,S)b_\gamma P_\gamma,\quad
 P_\gamma=1+\sum_i D_{\gamma i} Z_i^2,\quad 1\le |J|\le R ,
\]
where $D_{\gamma i}$ is the actual endpoint multiplicity.
The derivative of an endpoint variable under the hold is
included in $P_2$, as detailed below. The number of choices
of struck matrix factors is at most $(n+3)^R$, absorbed
in the path bound by a factor $C_R^{n+1}$. No division by a
matrix entry is made. Thus an entry zero in value can have
a nonzero derivative and must be kept.

Put $x_\gamma=\sqrt{b_\gamma}$. The absolute row and column
sums of the entrywise square roots of the two matrix envelopes
at a smaller positive rate are bounded by $e_y\le C e^{-cr}$
and $a_y\le C$, respectively. Use Cauchy–Schwarz with the
summable reduced exponential and the grid shell bound.
The per-step fixed cover factors can be included in these
constants. For a prescribed first endpoint the sum of the
quadratic prices is at most $C\sum_{n\ge1}e_y^n a_y$.
For a last endpoint the reversed path has the transpose
terminal matrix first, giving the same bound. In each
case the ordered labels inject into these paths. The
linear price is at most $C\sqrt S e^{-c r}$. Thus
\[
          \sup_i\sum_\gamma D_{\gamma i} x_\gamma
                                   \le\rho_y\le C e^{-c' r}.        \tag{4}
\]
This is uniform in the later choice of a subset. It is
important to majorize paths before the signed matrix sum.

For the product of $e^{u_\gamma}-1$ over a subset $A'$
each unstruck label contributes at most
$x_\gamma e^{2x_\gamma P_\gamma}$ by the scalar exponential
bound. Every positively struck label is a sum of terms with
the same exponential and at least one derivative of
$u_\gamma$. Use
$(b_\gamma P_\gamma)^j\le x_\gamma
 (x_\gamma P_\gamma)^j$ for $1\le j\le R$, $x_\gamma\le1$,
and absorb the powers into an increased exponential.
There are at most $R$ struck labels. The Leibniz count
$(1+|A'|)^R$ is bounded by $C_R^{|A'|}$, including the
empty case. Apart from one fixed polynomial the cost is
therefore at most
\[
      \prod_{\gamma\in A'} C_R x_\gamma\,
              \exp\left(C_R\sum_{\gamma\in A'}x_\gamma P_\gamma\right).
\]
By (4) the sum in the exponential is at most
$\rho_y(n+\|Z_J\|^2)$ for endpoints in the union of §2,
where $n=|J|$ again. Sum the remaining products by
$\prod_\gamma(1+C_R x_\gamma)$. Requiring at least one
label replaces this by the product minus one, gaining
$C_R n\rho_y$ up to its exponential. This gives (3) also
for arbitrary restrictions on the selected subset, such
as requiring a hit at the specified root. For unrestricted
root polynomials this last bound is weaker in size than
the single-list [root tilt](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/da017a51c23d800631a87904a14d685a1fd89f19/n1/research/dot_actual_old_signed_row_frame_and_doubled_physical_sources_20270101/B7SourceOnly/B7-actual-old-one-used-weighted-ratio-root-hit-fourth-moment-jan01.md)
and suffices in a connected size sum with spare cover.

## 4. Held rows and overlapping decision rules

Use the [full physical link change](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/da017a51c23d800631a87904a14d685a1fd89f19/n1/research/dot_actual_ratio_geometric_guard_and_native_root_reads_20270101/Step05/Step05-actual-first-one-used-mixed-held-kernel-score-dec31.md)
on each registered held active link, with all three colors.
Keep the smooth chart guard around every such hard read.
In held coordinates
$z_e=\sqrt y(\log(U_e\bar V_e^{-1})-\bar a_e)$.
A positive derivative at fixed $U_e$ costs at most
$C S(1+r+m)^C$ by the real predictor and copied-link
estimates. All other normalized arguments are held at fixed
$Z_i$. The log of the variable part of the marginal and
Haar factors is
\[
 -\tfrac12\log\det C_I-\frac{\beta}{2y}Z_I^t C_I^{-1} Z_I
                  -\sum_{\rm held}\log j(a_e),
                 \qquad C_I=C[I,I].
\]
Use the inverse of the **principal covariance**. Every
positive derivative of this logarithm is at most
$P_3(m,1+r,S)(1+|I|+\|Z_I\|^2)$ by inverse differentiation
and the uniform floor. There is at most one trace per
derivative of the logarithm. The quotient for the density
itself uses products over partitions of the derivative
indices, so the degree in $Z_I$ is at most $2R$.
Return to real coordinates, canceling the hold Jacobians.
This proves the required polynomial form for that entire
factor. For a finite selected list, differentiation under
the integral on a protected smooth germ follows by the
same Gaussian bound with a strictly smaller exponent
reserve and continuity of the covariance. Hard inputs
are fixed before this argument. A moving hard decision
outside the hold would require separate treatment.

For example, record a first failed test in a fixed ordered
list of hard fine predicates, adjoining its predecessors
with their true negative answers. Also include the no-failure
alternative when allowed. On a fixed physical history these
masks sum to one, including at boundary points with a
prescribed tie rule. Their input costs in §1 are bounded
by the maximum of their residual caps. This holds for a
tree of such decisions by induction, including multiple
tests of the same link and a branch which only reads an
initial part of the list. In particular, at the bare
insertion of [Insertions §2](../overlap_adjoint_20261205/overlap_division_insertions_dec24.md)
the first incident failure can be recorded on the same
links as the clover. Conditional on an incoming packing
and assignment, at most one such answer is true. All
assigned-set predicates use their true negative tests
on the registered hull. One must still sum over distinct
packing entries; they are not disjoint decisions just
because they have different names. Similarly the actual
row-matching choices are summed with their weights. The
proof uses the same direct repair samples on all those
arguments, never independent replacements of a repeated
history.

This proves (1) for the stated sums under the displayed
local analytic inputs. It removes a multiplicity for
changing the coordinate list in such sums. It does not
supply the stationary Gram estimates, the packing weights
or the remaining non-Gaussian connected sums. In particular
it is not by itself a bound on the complete physical
trajectory.
