# The two holomorphic translations and the weight-four obstruction

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Keep the physical AP hypotheses of
[Filtered multiplication](filtered.md), [Unequal distances](unequal-scales.md)
and [Weight four](weight-four.md). Use the reflected convention,
the class table of [Physical §3](../overlap_quantum_supercharge_rigidity_20261229/physical.md)
and the fixed lines of [Four products](four-products.md). Every
primitive below is a **local field** within an explicit cut. No
inverse of energy or momentum on the Hilbert space is used.

We give a test of the two missing instanton maps that avoids
measuring either $X(x)X(0)$ or $Y(x)X(0)$. It uses products
with the mass **and its descendants** and a linear calculation with
the physical charge and translation matrices. The test is sufficient.
We do not know its value on the selected continuum trajectory.

## 1. Product with translation descendants

Use the two holomorphic translations $p_i=P_{+i}$ and attach
two constant odd generators $\theta_i$ dual to their opposite
spin. Assign to each generator dimension $-1/2$, weight $-1$
and charge $-1$ modulo four. They anticommute with odd fields
and with $q$. Put
\[
 t=\theta_1\theta_2,\qquad
 D=q+\theta_1p_1+\theta_2p_2,\qquad
 \widehat U=\Lambda(\theta_1,\theta_2)\otimes U .
\]
Here $U$ includes the unit. $D^2=0$ by physical translation
covariance. The dimension bound on $D$ is $+1/2$ and it
preserves the filtration by $\beta=w+n$. A fixed total cut
uses only three original cuts, through $\beta,\beta+3/2,\beta+3$.
For example
\[
 D(A+\theta_i a_i+t b)
     =qA+\theta_i(p_i A-q a_i)
             +t(q b+p_1a_2-p_2a_1).                                \tag{1}
\]
Sum over repeated single indices. The sign before the curl is
positive with the generators on the left.

**Product lemma.** There is an even unital filtered product $m$
on this complex, linear over the exterior algebra with Koszul
signs, a chain map for $D$. Its form-zero restriction represents
the physical sphere product. It is associative up to a filtered
$D$-homotopy. Only this homotopy on a finite triple cut is needed.

Here are details about the simultaneous translations in this
lemma. Expand the two separated fields about their common movable
center, averaging their relative direction. For inputs of original
dimension sum $d$ first keep original outputs through $d$.
In each coefficient take the same linear finite part on germs as
the radius tends to zero, extending ordinary limits. Such a map
exists by extending a basis of the subspace with limits. This is
applied only to finite-dimensional local coordinates. It kills
every error tending to zero. Denote the resulting product by $m$
and extend over the exterior algebra by moving all generators to
the left. In particular no form is inserted by the product itself.

The finite part commutes with $q$ in the chain sense by
Filtered multiplication (1), and gives the same class by its
(3), applying a basis of annihilators of boundaries. It is
unital by the single-field Taylor formula. It commutes with
each simultaneous translation **on the nose**. In fact move
the center derivative onto the fixed separated exterior by the
translation Ward identity. Use the expansion through $d$ on
this differentiated exterior. Move the derivative back onto each
local output. The resulting expression through $d+1$ agrees
up to $O(r^{1-\epsilon})$ with the sum of the two expansions
on differentiated inputs through $d+1$, by separation of that
finite cut. This argument uses the error on differentiated
tests and does not differentiate a bound in $r$. If one of
the inputs drops dimension, expand it first at its actual order.
Additional orders in a larger cut have coefficients tending to
zero by the power bounds. This proves the claim for $p_i$ and
hence for $D$. Invariance under the compact symmetries follows by
using the equivariant angular average.

We explain the homotopy assertion since an arbitrary homotopy
for $q$ would not suffice. Repeat Filtered multiplication §§2–4
with the exterior algebra, $D$ and total dimensions on a fixed
total cut. Use Hom spaces of complex multilinear maps preserving
the lower bound on form degree given by the sum of the input
form degrees. No exterior linearity of the homotopy is required.

* On separated insertions the added differential is simultaneous
  translation times a generator. It is a derivation, and the
  antiholomorphic homotopies $H_i$ there anticommute with the added
  differential by translation covariance. Thus the annulus identity
  uses the **same** homotopy integrals. To realize the Hom
  differential on exterior readings, move a charge or simultaneous
  translation of an output onto the separated testers, coefficient
  by coefficient. For a translation the preceding center argument
  works through $d+m$ for any fixed additional allowance $m$,
  and equally on the separated triple at unequal distances.
  This gives the same errors in its (1) and (5), with a possibly
  larger finite separation exponent. In the argument by
  annihilators of boundaries one may first forget compact
  equivariance. The translated-error identity holds for each
  input and output coefficient, with zero slots for form
  degree above two.
* The integrated annulus maps preserve form degree. Their
  powers in (2) there are unchanged, since the exterior
  degree cancels between inputs and output. In (3) the limit
  modulo boundaries is represented by the above $m$ also for
  $D$: take the common finite part of the convergent class
  in that quotient. The construction of (4) uses only the
  nonincrease of excess by the Hom differential and finite
  splittings. It keeps the lower bound on form degree.
* For an inner homotopy increasing form degree by $j\ge0$,
  a component of total excess $k$ now has original excess
  $k+j/2$. The outer expansion is made through the original
  dimension corresponding to the same increased form degree.
  Hence its remainder in (8) there still costs
  $s^{k-\epsilon}r^{1-k-\epsilon}$.
  The permitted negative $k$ are bounded below on the fixed
  inputs, uniformly in the extra inner allowance. All
  comparisons of the direct triple with the nested expansions
  take place on the same finite lists of components. The
  inequality on the two radii can be imposed for all of them
  at once.

This proves associativity by the two orders of left multiplication
as in that proof. At form degree zero, with zero-form inputs,
the homotopy gives an ordinary filtered associator since the
extra variation of an input has positive form degree.

## 2. Two coefficients from products with the mass

Choose the same closed lifts $S,X,C=C_4$ as in Weight four, and
the same line $Z$ for both $X^2=pZ$ and $SC=uZ$ on the associated
graded cohomology. In what follows all products use $m$. There
exist invariant $D$-closed lifts
\[
          \widehat A=A+\theta_i a_i^A+t b^A,\quad A=S,X
\]
of the same **total** dimension and weight. Moreover there are
scalars $k,l$ and local primitives satisfying
\[
 \begin{aligned}
 D\widehat x &=\widehat S\,\widehat S-\xi\,1-t k X,\\
 D\widehat w &=\widehat S\,\widehat X-t l C .                         \tag{2}
 \end{aligned}
\]
The total dimension bounds on $\widehat x,\widehat w$ are
$11/2,19/2$. The notation $l$ here denotes a product coefficient,
not a scale index. In particular only two original derivatives,
the $p_i$, are used in calculating these coefficients.

Here is the cut check. Give a coefficient of form degree $j$ its
original dimension and weight, obtained from the totals by adding
$j/2$ and $j$ respectively. In each row the entries record the
upper $N=2\beta/3$ and the weight $n$ of the **residual to be
solved**, before taking a primitive. A residual of positive form
degree is closed under $q$ once the preceding equations are solved,
by $D^2=0$.

| equation | degree zero | degree one | degree two |
|---|---|---|---|
| $D\widehat S=0$ | given | $(3,1/2)$ | $(4,3/2)$ |
| $D\widehat X=0$ | given | $(7,5/2)$ | $(8,7/2)$ |
| first of (2) | $(4,0)$ | $(5,1)$ | $(6,2)$ |
| second of (2) | $(8,2)$ | $(9,3)$ | $(10,4)$ |

In the first two rows no relevant cohomology occurs, at the
assigned charge and upper bound. In particular $Y$ needs $N=10$.
For the third row only the unit occurs in degree zero, with
coefficient $\xi$ by the vacuum measurement, and the line of $X$
in degree two. In the fourth row the zero-form charge excludes
$X$. In degree two just $C$ occurs. These assertions follow by
the finite filtered cancellation of Physical §§4–5, including
all **lower** grades, stopping at the indicated bounds. No
incoming primitive is being used from outside a cut. This proves
the lift and (2). The two lifts are unique modulo filtered
$D$-boundaries at fixed leading fields: after subtraction
the degree-one difference has a doublet coefficient with no
cohomology, while the possible degree-two differences have
$(N,n)=(4,2),(8,4)$ respectively and no cohomology. The same
argument shows uniqueness of $k,l$ for this product. A change
of primitive at degree zero would first require a class at
$(4,1/2)$ or $(8,5/2)$, and then one in a degree-one doublet.
Neither exists. Subtract the $D$-boundary of each obtained
preimage successively. The last change is then $q$-exact.
This reasoning uses primitive shifts by $+1/2$ in weight and
$-1/2$ in dimension, hence at unchanged $N$.

## 3. The obstruction and the signed identity

Use the associator of §1 to write
\[
 D\widehat A=(\widehat S\,\widehat S)\widehat X
                     -\widehat S(\widehat S\,\widehat X).
\]
The total dimension bound is $25/2$. The same bound holds for
\[
 \widehat Y=\widehat x\,\widehat X-\widehat S\,\widehat w-\widehat A
                      =Y+\theta_i y_i+t y_{12}.
\]
Its zero-form term is the secondary source of Weight four (2).
By (2) and the derivation identity,
\[
       D\widehat Y=-\xi\widehat X+t(l\,SC-k\,XX).                    \tag{3}
\]
No interchange of $X$ and $S$ at finite separation is needed.
In particular $qY=-\xi X$. If $\xi\ne0$, this specifies the
nonzero associated graded class of $Y$ uniquely, at fixed $X$.

Here is a way to read the last line of (3) without a product
of two $X$ insertions. Use just the physical matrices to solve
\[
 qY=-\xi X,\quad w(Y)\le25/2,\qquad
 qy_i=p_iY+\xi a_i^X,\quad w(y_i)\le13 .
\]
When $\xi\ne0$ any solutions of the indicated quantum numbers
suffice. For $\xi=0$ use the secondary $Y$ or fix its class
explicitly. The residual defining $y_i$ has $(N,n)=(11,3)$
and is closed, since $q a_i^X=p_i X$. Define $\Delta$ by projecting
\[
     [p_1y_2-p_2y_1+\xi b^X]=\Delta[Z]
                       \quad\text{through }(N,n)=(12,4).            \tag{4}
\]
The expression is closed since $q b^X=-p_1a_2^X+p_2a_1^X$.
Use charge zero, so the lower $C$ is excluded. The class
is taken **before** allowing the incoming arrow from $N=16$.
Equivalently one may project to the top graded cohomology
here. Any difference of the $Y$ choices is $q$-exact within
the cut by the injectivity of the first lowering on its line
when $\xi\ne0$, or by the fixed class condition. Absorb this
change by a $D$-boundary. The degree-one ambiguity is then
closed through $(11,7/2)$, with no class. Removing a second
$D$-boundary changes (4) only by an exact term. Finally a
change $\widehat X\mapsto\widehat X+D B$ with vanishing
zero-form change is absorbed by $\widehat Y\mapsto
\widehat Y-\xi B$ with $B$ of positive form degree.

Taking the degree-two component of (3) removes $q y_{12}$.
We have therefore proved the physical identity
\[
                          \boxed{\ \Delta=l u-k p .\ }              \tag{5}
\]
In particular the sign of the correction in (4) depends on
the minus sign in $qY=-\xi X$. Leaving out this correction
on the full filtered complex need not even give a closed field.
On the associated graded of (4) the correction has lower
dimension, so one can also compute $\Delta$ by two successive
translations with a single intervening inverse of the diagonal
charge on its image, on the calibrated top symbol of $Y$.

**Consequence.** If $\xi\ne0$, either $u=0$ or
$\Delta\ne l u$ suffices to lift both weight-four lines.
Indeed the inequality forces $p\ne0$ by (5), without any
division by $k$. In this test one need not determine $k$
or the ordinary product of two $X$ fields. In particular
$l\ne0$ and $\Delta=0$ suffice **without knowing $u$**.
Only the second product in (2) is required to read $l$.
It consists of a mass, or one of its two levels of local
descendants, beside $X$ or its descendants. If the two lines
survive one must instead have $u\ne0$ and $\Delta=l u$.
These statements use the implication of Weight four §3,
and do not assign a nonzero value to any unmeasured matrix.

[Checks](test_np_translation_square.py) cover all the cuts,
the exterior signs in (1)–(5) and changes of descent primitives.
