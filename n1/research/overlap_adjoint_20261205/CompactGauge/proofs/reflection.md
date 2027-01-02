# The physical reflected form at nonzero spacing

## Support and the equation rows

Fix an even selected cube, axes and
$p=(k+1/2)a_0$ and $p+D_0/2$ in the normal coordinate.
On the positive side take a finite family of ordered
gauge singlet words in [the physical norm](normalized.md).
Use a strictly positive physical margin $\delta$ for
the supports of all profiles, positions, paths, cells,
stencils, endpoints, coefficient arguments and tags.
For retained auxiliary variables include
[the two margins](halves.md) on their actual levels.
One can decrease $\delta$ to leave a common margin
also after pulling them back. In child units the
original $8L_{l+1} b_l$ pays $b_l$ for the enlarged
read, leaving $8 b_{l+1}+2$ or more. Equivalently
the sum of the remaining physical enlargements
is a convergent geometric sum smaller than the
initial buffer. For the profile birth at $t$ its
actual stencil radius tends to zero. This covers
every compact positive-time physical test after
placing the planes in the unused open strips,
using sufficiently fine levels for a fixed support.

For time reflection through this link plane use the
[antilinear reversal](block.md) with spin $S=C\gamma_4$
and signed site reflection $r$. Other axes use the
transported spin frame. Reflect every path including
the actual rounding convention, the upper normal
corner of each reflected cell, and the order and
orientation of every run. Do not rerun a lower-corner
rule on the reflected support. The kernel of a
shared birth is integrated once in each half on
that half's ordered product. No birth is shared
between the two sides. In particular

$$
 \overline{D(U^\theta)} S r
     = C D(U^\theta)^*\gamma_4 r=S r D(U),\qquad
 S^T C^{-1}S=-C^{-1}.
$$

Thus the equation has the same reflected spin as
the ordinary row. The self-subtraction involving
$DC^{-1}$, the mixed pair, the noise and all incident
skew forms are negated after conjugation and before
reversal. This includes the factor
$a(\min(h,h')-1)/2$ on the **two** reflected widths.
A reversal of $2j$ odd slots gives $(-1)^j$, canceling
the $j$ minus signs of any complete pairing.

To give strict separation to the insertions, truncate
the [Legendre sign](finite.md) through
$R=\lfloor\delta/(16a)\rfloor$ in the equations
and their self-subtraction only. Its range is $2R+1$,
including all paths in a product at a given degree.
It obeys the same reflected matrix relation termwise
since the polynomial commutes with $H_W$. Use the
actual overlap throughout the action. The normalized
error for this finite family, including a change
between joint and separate self-subtractions, is at most

$$
 C_{D_0}\exp[C_{D_0}(1+\log^2(1/a))]
             \left(\frac{7-1/\sqrt2}{7+1/\sqrt2}\right)^{R+1}.
                                                        \tag{1}
$$

Indeed expand a fixed number of elementary rows in
individual sites. The counts, entry norms and all
powers of their specified rescalings are polynomial
in $1/a$ at fixed period, with at most $C(1+\log n)$
widths per row. A changed entry gains the displayed
geometric tail, also across the plane since its
truncation is zero there. Apply [the individual
site bound](rows.md) with no additional local rows
to the remaining undivided simple coefficient.
Onsite raw contacts have norm one. An incident
pair uses the contracted column of norm at most one.
An output-only exponential on $4d V_t$ coordinates
costs at most $e^{C V_t}$ by skew normal form.
Pay $e^{C V_t}$ also for the physical profile
at its actual start $t$. Thus $K'_t e^{C V_t}$
and the remaining fixed-degree powers fit in (1)
at the moving stop. The central finite-degree
curvatures cost at most fixed powers of $g_0^{-1}$
even before the local Gaussian estimate. Their
subtraction coefficients have polynomial cost
by the finite mode sums, and nonzero spin inverses
and omitted origins have the bounds of [the
toral product](toral.md). Central empty boson
ratios are bounded there as well. This proves (1)
in full variation on the given arguments, without
a lower bound on any twisted coefficient.

With the truncated prescription the corrections
between disjoint halves vanish. Indeed every contact
other than the equation self-pair already uses
overlapping column positions. Scalar Taylor
subtractions and initial diagonal lifts acting
on both sides require a common position. For the
central [closed contractions](free_graph.md)
the numerical coefficients used at coincidences
are equivariant. The untwisted spin kernel transforms
by the two displayed matrix identities, and the
Gaussian curvature projection by the two exterior
axis signs since reflection is an orthogonal chain
map with oriented faces. Wick terms, root averages
and the radial Taylor cutoff commute with those
transformations. These coefficients are evaluated
on the coincident jet, so none crosses the plane.
For the simple marked lists the corresponding
assertion with ordering is [the half calculation](halves.md).
This supplies exact factorization of the insertion
at fixed microscopic fields, before taking its
expectation. To use the full equation contact
identities one may return to the full joint
formula at cost (1).


## The half integral is a word on the folded links

At fixed component seams apply [separation at the
cut](isolation.md) in the physical comparison of
[the full coefficient](normalized.md). Bring the
measured simple slots together with the permutation
sign. For one half keep the actual central arguments
and all remaining simple auxiliary and marked
arguments fixed. Evaluate the applicable small-width
means of [the stencils](graph.md), then integrate
$\widehat Z E$ and the indicated graph readings on
that half's box samples. Use all width components
in one polynomial before extracting a coefficient.
Convert to field order as in [the original words](frame.md).
A measured odd block gives zero. The remaining
half-word is a finite sum on the other slots with
bounded varying multipliers, by the orbit bound and
the gauge budget. For a fixed list assign each of
its labels a fixed positive share of the radius and
extract it. This proves the uniform multiplier
bound on the list, including for a Borel argument
on the auxiliary and measured graph together.
The statement of boundedness here concerns the
multipliers obtained from the simple integration.
Explicit central spin and curvature insertions
are still present.

To check the domain on the original group, fix the
spatial components in the cut frame. Lift the links
of the interior to the product cover, using fixed
component representatives on the seams. At every
interior face the collar picks at most one correction
in the kernel by [the separation of lifts](finite.md).
On support it picks one. Its compatibility is the
[component law](index.md). The correction on these
faces and the restriction of the component system
suffice for this entire half evaluation. In particular
the box drawings require primitives only on
contractible boxes, and every small-width mean uses
a contractible stencil in its lifted frame. Extend
the half coefficient by zero on failed interior
collars. The restrictions of an admissible configuration
to a half never require this extension.

For another choice of an interior lift by a kernel
one-cochain use the corresponding relift on the
sample links. The law pushes forward as proved
in [the box construction](isolation.md). On the
auxiliary edges it pushes forward by subdivision
of the same one-cochain by [the frame identity](frame.md).
The central link gets its actual translated value
on every occurrence. On an open physical product
the two central factors multiply to the identity
in $G$. For connected vertex changes the sample
law permits the change of variables at **every**
vertex. Transport on a run changes by exactly
the two endpoint actions. At a common endpoint
apply one change on the entire tensor there,
including all still open auxiliary indices.
All internal actions cancel in noncommuting order.
The projected word is therefore invariant under
connected gauges, and independent of the lifts.
This also works on a joint singlet with nonsinglet
constituents. The same vertex calculation on the
remaining finite frame labels uses the actual
permutation and diagram actions. The full product
is averaged if required. Neither this integral
nor the conditional pullback of the remaining
simple history needs an exit component. The latter
claim uses the deletion argument for the entire
interior in [the buffer proof](halves.md).

Consequently these functions on the actual half
are the **same** at all temporal component choices
with the same spatial data. They transform into
their reflected versions, since the means transform
with the stencils, the second sample law is reflected,
the surviving measured block is even and the
complete-pair signs cancel as above. No transposition
of the remaining odd factors has been dropped.
For example exchanging two odd constituent blocks
in reaching the separated order costs $-1$.
On reflection the reversed order gives the conjugate
tensor with reversal on the unintegrated word.

The leading profile marginal can be taken at $t$
on both sides, changing it back from $N$ by
[the two starts](radius.md). The error at fixed
period is at most $C M_{s,t-1}^{-1/40}$. For
the transfer to the simple heat comparison now
use the same physical numerical insertions and
[the actual conditional kernels](comparison.md)
below $t$. On each fixed correction representative
this costs $2^{-N/4} e^{C A_t}$ against the simple
part of the half products. To integrate this estimate
with the central factors it is essential to use the
representative **before** a link-dependent choice of
lifts. There the central arguments of the multipliers
are precisely the observed central graph, explicit
central fields and gauge stencils of the original
list. For each stencil use the independent position
expansion of [the mixed bound](continuation.md) on
its own side. At fixed degree $b$ integrate the
central conditional coefficient sum on these same
arguments, with cost at most $C_{D_0}e^b$ on
surviving sheets and the suppressed estimates on
the others. The numerical and signed spin factors
can be expanded first in the fixed external basis.
In particular the heat error is multiplied by
a fixed-period bound. A supremum charge of
$g_0^{-1}$ per central field against this error
would not suffice. Lift independence just proved
allows folding again after the comparison.


## Positive sum and physical lower bound

Let $K$ be the kernel of the component action on
the Lie center. First drop tuples outside $K^4$
at fixed period. For the original physical integral
their total effect on the finite family is at most
$C_{D_0}g_0^{1/3}$ by [the mixed estimate](normalized.md),
including spin origins. Use the **whole** positive
physical denominator still. For tuples in $K^4$
keep the original folded gauge action with the
comparison coefficients on simple factors. Include
all its corrections even when the toral class
is nonzero. The spin on the Lie center always has
the free four-cut symbol on these tuples.

At the finite lattice the central spin alone has
a positive reflected form. Indeed apply the
[channel proof](cut.md) with identity color hops
and no gauges, zero comparison mass and heat time
$u$ on that block. After the scalar removal
$e^{-u\operatorname{Tr}|H_W|/2}$, [the paired
preparation](comparison.md) tends in finite norm
to the occupied ket as $u\to\infty$. Its empty
coefficient is strictly positive by the
[antiperiodic symbol](finite.md). Thus the
central form is positive including arbitrary raw
words, as well as centered ones by the disjoint
contact conversion. This argument uses a limit
at **fixed spacing**. It has no heat error on
this block.

Fix a commuting spatial triple $\boldsymbol b$ in
$K^3$. In the folded integral the temporal component
is summed with equal weights over
$C_F(\boldsymbol b)\cap K$ by [the exact count](count.md)
before lifting. Apply [the folded projector](cut.md)
on this subgroup with the trivial representation.
In particular the factor for each temporal component
is the original coset integral with probability
Haar. Unequal cohomological multiplicities in the
lifted description are already contained there.
Tensor with the central spin form just proved.
For words $A B$ in simple and central spin order,
$(\Theta B)(\Theta A) A' B'$ puts the two central
slots together with sign
$(-1)^{|B|(|A|+|A'|)}=1$ on the nonzero terms.
Thus tensoring the forms uses the ordinary positive
matrix product on each parity block. More explicitly,
expand in all central spin monomials on the half,
moving the central gauge coefficients to the folded
gauge word. The positive numerical central matrix
is a sum of outer products, giving a sum of positive
folded forms with the corresponding linear
combinations of half-words. This allows joint
coefficient functions of the central curvature,
sampled graph and simple auxiliary draws.

Restore the common factors in the comparison.
At fixed $N$ the ratio
$\mathcal Z_{\rm ref}/\widetilde{\mathcal Z}_{\rm ref}$
is a positive scalar independent of the tuple.
Multiply the entire folded comparison by it and
use the original division by $I_G(1)>0$. This
is exactly the termwise comparison in untwisted
units by [the count and pressure bound](normalized.md).
All spatial triples carry the same positive
component prefactor. Summing preserves positivity.
For $d=0$ only the component projector remains.
For connected groups the finite projector is the
identity. No sign for a single corrected class
with a nontrivial exit is needed.

For the actual normalized reading $\omega_N$,
positive words $P_i$ and complex numbers $c_i$
we have therefore proved

$$
\begin{aligned}
 \operatorname{Re}\!
 \sum_{\substack{i,j\\\mathrm{word\ labels}}}
  \bar c_i c_j\,\omega_N((\Theta P_i)P_j)
 &\ge -C_{D_0}
 \left(\sum_{\substack{i\\\mathrm{word\ labels}}}|c_i|\right)^2
 \bigg[
 e^{C_{D_0}(1+\log^2(1/a))}
   \left(\frac{7-1/\sqrt2}{7+1/\sqrt2}\right)^{R+1}
                 +g_0^{1/3}\\
 &\hspace{26mm} +y^{-1/100}+ M_{s,t-1}^{-1/40}
                    +2^{-N/4}e^{C A_t}\bigg].
\end{aligned}
$$

Here $g_0$ in the error denotes only the central
coupling. Omit absent-block errors. All fixed
family and margin constants are included in
$C_{D_0}$. The other elementary and separation
errors are bounded by $C_{D_0} y^{-1/100}$ past
onset. Hermiticity follows by the finite reflection
law, the sign calculation and the use of the same
joint data. Smaller singular values, including
zeros, were allowed before taking any of these
estimates. The error tends to zero at fixed period
since $A_t=o(N)$ and $t\to\infty$. Impose these
bounds with increasing compact supports, positive
margins bounded below by $1/j$ and finite degree
at stage $j$ of the common selection. Smooth joint
tests use the summable Fourier estimate of
[the full norm](normalized.md) in the open halves.
The result is a prelimit estimate on the stated
physical class and its normalized, renormalized
insertions. It supplies no claim of exact positivity
at finite spacing for the interacting overlap.
