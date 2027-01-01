# Change of the fermion spin signs in the local Ward tests

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use periodic links, no magnetic twist
and the **selected AP periods themselves**, tending to infinity.
Assume the AP construction hypotheses of
[Slab moments](slab-moments.md) and
[Reflection §1](../overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md).
We use its comparison preparation for the other spin structures.
No physical spectral gap, comparison of positive vacuum lower
bounds, or control of fields with separations proportional to the
period is needed.

## 1. Statement for local words

Write $I\subset\{1,2,3,4\}$ for the axes made periodic, leaving
the rest antiperiodic. Use the mixed Gram readings $D_I$ of
[Spin reflection §§1–2](spin-reflection.md), always with the
same preparation, wave, normalization and retained physical
fields as for $A$, with the changed seam signs. In all cases
form the local readings
\[
                    w_I(F)=D_I(F)/D_{\varnothing}(1).              \tag{1}
\]
Each expression in (1) is first a regulator reading. The
notation below denotes any joint limiting readings in the
order of Reflection (1), i.e. cutoff first at fixed retained
start and period, then the start, then the period. The AP
comparison denominator has the physical normalization in
the limits by the same unmarked comparison. Use separation
from seams on each fixed window, holding its lift fixed.
All assertions can be read as ordered upper limits over
sequences realizing a joint accumulation point. We explain
existence for the test lists below.

Let $F$ be any even finite linear combination of ordered
products of separated smooth local physical fields in a
fixed bounded region, including the empty product. Keep
the AP centering constants and all signs of field order.
Write $z_F$ for its Euclidean value in each vacuum sector
of [Sectors Theorem 3](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md),
and $\mu$ for the original sector law. There are real
measurable functions $a_I$ on these **same** sectors such
that
\[
 \boxed{\quad w_I(F)=\int a_I z_F\,d\mu,\qquad
        a_\varnothing=1,\qquad
       |a_{I\cup\{i\}}|\le a_I\quad(i\notin I).\quad}              \tag{2}
\]
In particular $0\le a_I\le1$ whenever there is at least
one AP axis. For the fully periodic signs one only needs
$|a_I|\le1$. The bound on the real density in (2) is
pointwise almost everywhere. It is stronger than an upper
bound on the empty reading.

For a finite request one can use a joint accumulation point
including the indicated words, all spin structures and the
supplementary countable family of tests in the proof. The
density need not be independent of the chosen accumulation
point. The statement on a common test family follows also
by compactness on products. Whenever $z_F$ is the constant
$c$, we obtain without subselection
\[
            \lim_{\rm ordered}\left|
                \frac{D_I(F)-cD_I(1)}{D_\varnothing(1)}
                             \right|=0 .                            \tag{3}
\]

## 2. A single seam with all other signs held fixed

Suppose $i\notin I$ and write $J=I\cup\{i\}$. Put the supports
of two even words $F,G$ on the same strict side of an axis-$i$
plane. Use $\Theta$ for the physical reflection there. At
the comparison preparation the signed exit string in Spin
reflection (2) is a self-adjoint contraction on the Gram
sum. The other seams are internal to each half. Therefore
\[
 \begin{split}
 |D_J((\Theta F)G)|^2
    &\le D_I((\Theta F)F)D_I((\Theta G)G),\\
 D_J((\Theta F)F)&\in\mathbb R,\qquad
             |D_J((\Theta F)F)|\le D_I((\Theta F)F).               \tag{4}
 \end{split}
\]
The right-hand diagonals are nonnegative. Here and throughout
one uses the full linear combinations inside the two halves.
The statements pass to retained starts by the separate
conditional draws of Spin reflection §2. We use planes
$(k+1/2)a_0$ of Reflection §1, independent of the retaining
depth. For any prescribed finite list of such planes the
support condition holds eventually. The other plane is half
a period away. Seam representatives for the exit may be
chosen off the entire fixed cluster including its reflection.
Changing the cut there is a site sign transformation, including
on the lifted spin arguments, with a common local frame on the
cluster. We need no translation invariance of a changed-sign
functional.

Dividing (4) by the appropriate AP powers now proves
boundedness for any fixed list by induction in the number
of changed signs. Indeed use $F=1$ in the first line, and
the lower-sign list only gains a fixed reflection at each
step. The AP list converges to the known physical readings
under the ordered limits. An arbitrary fixed cluster can be
put in the strict half at a finite distance by taking a plane
far enough to its left. Reflection doubles its extent by
a fixed amount for the next step. For any finite iteration
all required planes fit eventually. Hence diagonal extraction
on increasing finite lists works, with $w_\varnothing=\omega$
and $0\le w_I(1)\le1$ when an AP axis remains. All fixed
inequalities (4) persist, in the units (1).

## 3. Passing from spatially separated copies to a density

Two facts about the AP vacuum functions will be useful:
\[
 \begin{split}
 z_{(\Theta_H F)F}&\longrightarrow |z_F|^2
                                      \quad\text{in }L^2(\mu),\\
 \overline{\operatorname{span}\{z_F:F\ {\rm even}\}}^{\,L^2(\mu)}
                                  &=L^2(\mu).                       \tag{5}
 \end{split}
\]
Here the plane moves to the left by $H\to\infty$ along the
common planes after taking all limits. The first assertion
is heat convergence as in Slab moments (4). To justify it
on any of the axes and for general separated words, split
smooth supports into finitely many small pieces and rotate
the two copies together in four-space. For each choice of
pieces choose a time projection with a strictly positive
component along the separation and with distinct projections
of the points within each copy. Such directions exist by
avoiding finitely many hyperplanes. A sufficiently fine
partition works by compactness and the initial positive
separations. This allows the bounded slab representation
of both words. The intervening heat and spatial translation
converge strongly to the invariant projection as in Slab
moments §4. The reflected word has the complex conjugate
sector value: rotate the reflection plane to a time plane,
use the adjoint rule of Sectors (1a), and use Euclidean
rotation covariance in almost every sector from its §4.
For overlapping projected times the rule follows first
at distinct times and then by continuity at distinct points,
or by approximation in the smooth test spaces. The sector
point functions at positive separation have a uniform bound
by the common sector heat estimates and a finite choice of
projection directions. This proves the first part of (5).

For density, the separated smooth words in positive time
generate the Hilbert space by Operators, Lemma 2(c), with
smooth approximation of point vectors. Project onto the
invariant subspace. Odd vectors project to zero. The even
projections are precisely $z_F$ acting on the vacuum, by
the same sector decomposition. The invariant subspace is
$L^2(\mu)$ with the vacuum represented by one. This proves
the second assertion. In particular it suffices to include
a countable total family and the required reflections and
rational linear combinations in the joint extraction.

Now induct starting at $a_\varnothing=1$. Apply (4) to the
empty word and $F$ on the moving half, then use (5):
\[
                  |w_J(F)|^2
       \le w_I(1)\int a_I |z_F|^2\,d\mu\le \|z_F\|_2^2 .
\]
Thus $w_J$ depends only on $z_F$ and extends to an $L^2$
functional with density $a_J\in L^2$. Use the second line
of (4) on $(\Theta_H F)F$ and pass to the limit again:
\[
     \int a_J |z_F|^2\,d\mu\in\mathbb R,\qquad
     \left|\int a_J |z_F|^2\,d\mu\right|
                          \le\int a_I |z_F|^2\,d\mu .               \tag{6}
\]

One needs more than $L^2$ density to insert an indicator in
(6) at this stage. In fact the span in (5) is dense in
$L^4$. To see this start with a countable total family of
bounded sector functions from (5), including one and their
conjugates. These generate the full sigma algebra modulo
null sets by $L^2$ density. Every finite product of them
is an $L^4$ limit of functions of single words. Translate
the factors apart along one axis and use the same projection
argument as in (5), with an arbitrary fixed number of
copies. Uniform bounds from the separated slab operators
upgrade the convergence from $L^2$ to $L^4$. Include these
translated products for integer sequences of distances in
the test list before extracting. Polynomials in finitely
many of the bounded functions and their conjugates are
dense in $L^4$ of their joint law by continuous approximation
on the compact range closure. Finite-coordinate functions
are dense for the generated sigma algebra, proving the claim.
Approximate any indicator by $z_F$ in $L^4$, so the squares
in (6) approximate it in $L^2$. This proves reality and
$-a_I\le a_J\le a_I$. If an AP axis remains, positivity
of $w_J((\Theta_H F)F)$ on that axis proves $a_J\ge0$
in the same way. Apply this to every edge of the cube of
signs with the same joint limits. This completes (2).
The ordered assertion (3) follows by extracting from any
hypothetical violating subsequence.

## 4. What this gives for the supercharge

Every relation between separated local tests that holds in
almost every vacuum sector holds with all the weights in (2).
For instance choose any local word $X$ of odd total parity
and take the sum $F$ of its separated charge variations in
field order, with their Koszul signs. Under the assumptions
of Sectors and Operators, $z_F=0$ for each of the four
supercharges. One way to check this is to act on the ordered
heat representation in a sector. The charges commute with
the heat and spatial translations and kill both vacuum ends.
Their graded commutators with the field slots give the
ordinary charge variations. Heat margins bound the charge
by the energy estimate. For distinct points use a generic
time direction as in (5), rotating also the charge components.
Thus (3) gives vanishing of this sum for the changed spin
signs. The same conclusion holds for a separated identity
of a shell and its interior variation valid sectorwise.
This is a comparison for the AP representatives of the
variations. It does not assign a charge to an arbitrary new
choice of renormalized composites.

For unit-integral disjoint fixed mass profiles it gives
\[
 \lim_{\rm ordered}
 \frac{D_I(S(f_1)\cdots S(f_{2k}))-\xi^k D_I(1)}
      {D_\varnothing(1)}=0 .                                       \tag{7}
\]
Indeed the sector expectation equals $v^{2k}=\xi^k$ by
Sectors, Theorem 4(b) and Neutral test §2. The same argument
works with the reflected chirality throughout. The conclusion
uses neither a seam-crossing conserved charge nor a global
constant spinor on a partly thermal torus.

There is also a useful divided version when $i\notin I$,
$J=I\cup\{i\}$ and $b_I=w_I(1)>0$. For any local $F$,
\[
 \left|w_J(F)-\frac{w_J(1)}{b_I}w_I(F)\right|
 \le \sqrt{b_I^2-w_J(1)^2}\,
 \left(\frac{\int a_I |z_F|^2\,d\mu}{b_I}
           -\left|\frac{w_I(F)}{b_I}\right|^2\right)^{1/2}.          \tag{8}
\]
This is the covariance bound in the probability law
$a_I d\mu/b_I$ applied to $z_F$ and $a_J/a_I$, zero on
the null set for that law. The latter ratio is real with
absolute value at most one. If $b_I=0$, all descendant
densities on the sign cube vanish instead. Neither assertion
needs positivity of the fully periodic density.

The preparation in (1) matters. For the ordinary microscopic
mass pair one can use the fixed-side comparison of
[Moving pair](moving-pair.md) on each selected side when its
absolute estimates and the empty comparison hold there, taking
the start limit **before** increasing the side. The positive
AP denominator must have its stated fixed-side limit in the
same scalar convention. No assertion here divides by a small
auxiliary denominator, transports a preparation without its
comparison, or applies (7) to a small side held fixed when
the selecting AP period tends to infinity. In particular
a nonzero absolute signal and the physical AP construction
are still required for a nonzero lifting from this route.

[Finite checks](test_np_spin_sectors.py) cover the cube
inequalities, changes of sector weights, and the singular
cases of (8).
