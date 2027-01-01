# The four local Ward operations on completed words

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We give the contact formulas
on the original four-AP prescription of
[Contact dimension](contact-dimension.md), at arbitrary finite
weight and arity, for the physical charges of
[Common domain](common-domain.md). We retain all numbers
and all derivatives of the current test. The prescription
determines the coefficients by finite linear readings and
limits. It need not set individual seagull terms to zero.

## 1. The labels and signs

Work first with one component $q$ of the two Weyl doublets
in the unrescaled units with mixed bracket $a\,\partial$ in
spinor coordinates. Denote its current by $J_\mu$.
Fix a filtered section of the physical local fields into
the original field labels, using centered representatives
and adjoining the unit. Include the actual current
representatives in the section. Their highest parts
are independent by [Physical brackets](physical-brackets.md)
and both trace parts are independent by
[Current descent (5)](current-descent.md). These
are four distinct irreducible spin and character
types. Use the
same section in every sublist. Choose it equivariantly
for the finite symmetries by averaging and using invariant
complements. Denote the completed insertion of a smooth
word by $T$. It includes the ordered counterterms of
[Fixed period §3](fixed-period.md) and the final scalar
average. A unit argument is integrated out.

For a list $I$ of ordinary fields $V_i$ of dimensions
$w_i$, write $x_i$ for their arguments. A test $F$
is a smooth compact function of them all. In some
formulas $F$ also has the current argument $y$. In
a nonempty subset $S\subset I$ let $x=x_{i_0}$ for
the first member $i_0$ of $S$, and set
\[
        z_i=x_i-x\quad(i\in S\setminus\{i_0\}),\qquad
                     z_0=y-x .
\]
Use $\partial_z^\alpha$ on the ordinary relative
coordinates only, and $\partial_0^\lambda$ on $z_0$.
Use derivatives of the **test**, with no additional
delta-derivative signs. Write $F_{S,\alpha,\lambda}$
for the resulting jet restricted to the small diagonal
of $y,S$, keeping all untouched arguments. Put
$\varepsilon_S$ equal to the Koszul sign of bringing
$S$ to the front in order. The collapsed field will be
the first among the ordinary fields, of parity
$1+\sum_{i\in S}|V_i|$. Thus for a singleton the sign
becomes the usual variation sign after moving its
output back to the original position. We use the
current first in the word.

## 2. Local distribution formula

There is a unique family of multilinear fields
$L^q_{S,\alpha,\lambda}$ in the separated quotient
with the specified section and choice of normal variables
such that
\[
 \begin{split}
 \sum_\mu T(J_\mu,V_I;\partial_{y_\mu}F)
    &=\sum_{\emptyset\ne S\subset I}\varepsilon_S
       \sum_{\alpha,\lambda}
        T(L^q_{S,\alpha,\lambda}(V_S), V_{I\setminus S};
                                      F_{S,\alpha,\lambda}),\\
 w(L^q_{S,\alpha,\lambda})
    &\le \sum_{i\in S} w_i+\tfrac12-4(|S|-1)
                                  -|\alpha|-|\lambda|.              \tag{1}
 \end{split}
\]
Equality holds in Schwinger readings, including against
every completed smooth exterior disjoint from the group,
and on the positive-time word domain. It uses plus
flux on the left. The insertion of the distributional
divergence has the opposite sign. The unit is available
whenever the bound permits it. In particular
\[
 L^q_{\{i\},0,0}(V_i)=q V_i.                                        \tag{2}
\]
For arbitrary tests one must keep $\lambda\ne0$ in
(1) even for a singleton.

**Proof.** Use induction on the number of ordinary
arguments. For no arguments the current flux with any
compact test away from the exterior vanishes by
[Full divergence](full-divergence.md), after the two
limits. Take the left side of (1) for the current and
$I$ and subtract the terms from proper nonempty subsets.
The residual is supported on the total diagonal. In fact
a neighborhood of every other configuration splits into
the current with a proper subset in one region and the
remaining labels outside with positive margin. Use
a partition of unity and product tests between the two
regions first. By the subset property of the original
prescription, the outside group, with **all** of its
internal contacts, is an allowed exterior. The induction
gives exactly the terms inside, since all other restrictions
of the jet tests vanish. Approximation in the finite joint
distribution seminorms removes the product restriction.

The total weight in Contact dimension (5) for this
residual is $d=\sum_I w_i+9/2$ on $p=|I|+1$ slots.
Indeed the current has weight $7/2$ and the derivative
of the mesh shape costs one power of $M$. The same
estimate holds for every subtracted term. For
$k=|\lambda|+|\alpha|$ the restriction costs $M^k$.
The new number of slots is $p-|S|$ and by (1) on $S$
their total weight is at most $d-4|S|-k$. The full
exponent including this jet is therefore at most
\[
           k+d-4|S|-k-4(p-|S|)=d-4p .
\]
For a numerical output one integrates out one more
variable of volume $O(M^{-4})$, giving the same
power. Derivatives on a joint profile are taken before
the restriction, so no contact is lost at the next
step. All families retain the output estimate through
any sufficiently large fixed $u$. Apply Contact
dimension (5) with base the first ordinary argument.
It produces precisely (1) for $S=I$, including
independence of the exterior and uniqueness. Positivity
of the word inner product and tests against all
reflected words give the asserted vector identity when
the projected supports lie in positive time.

Finally take one ordinary argument and $F=f(y)g(x)$
with $f=1$ near its support. There is no diagonal
subtraction involving the two actual supports of
$\partial f$ and $g$. Local flux (2) gives (2)
against all separated exteriors. This also determines
the unit coordinate, since the vacuum reading is
included. The use of a
quotient representative here is legitimate also with
overlapping exterior arguments. In the approximation
of Contact dimension §4 one can first keep each
smooth replacement on the full list, before factoring
out the separated kernel. The approximation by
separated words uses only the error in (1) there on
that full list. Applying it to the exterior then
annihilates the kernel on a disjoint insertion.
No inverse in a nonzero-index vacuum has
entered the argument.
## 3. Evaluation and the iterated operations

For fixed $S$ use (1) in proper-subset order. For
each $(\alpha,\lambda)$ allowed by the last line
take the joint test
\[
      g(x)\frac{z^\alpha z_0^\lambda}{\alpha!\lambda!}
                                  \chi(z,z_0),
\]
where $\chi$ is compact and one on a neighborhood of
zero, within the margin to the detectors. The jets of
this test at the small diagonal vanish except for the
chosen one. After subtracting the already determined
terms, the resulting readings are exactly those of
$L^q_{S,\alpha,\lambda}(g)$ on the chosen detectors.
Use the fixed finite left inverse on the indicated
field cut including the unit. Thus at any given arity
all entries, including multiple intersections and
numbers, are specified by a finite triangular algorithm
on actual limits. To use only lattice readings take the
fixed-period cutoff limit of each completed word of
Fixed period §3 and then the selected volume limit
before the indicated finite linear algebra. Each
ordered $J$ label is the same linear combination of
the original current columns as in Common domain. In
particular this procedure requires no model for the
distribution on an instanton-size interval.

Take $f=1$ near the entire support of a compact
ordinary joint test $G$ and $F=f(y)G$. Write
$\mathbf q$ for the operation on test words
\[
  \mathbf q(V_I;G)=
   \sum_{\emptyset\ne S\subset I}\varepsilon_S
   \sum_\alpha
       (L^q_{S,\alpha,0}, V_{I\setminus S};G_{S,\alpha}).
                                                                    \tag{3}
\]
Here $G_{S,\alpha}$ is just the ordinary relative jet.
All $\lambda>0$ terms drop out because $f$ is constant
there. This gives the **total** action of the charge on
the completed word, including its lower arity corrections.
The same construction applies to all components without
changing $T$ or the section. Superposing test words
causes no ambiguity after insertion. For example changing
the first member used as the base changes the normal
jets by a linear substitution and tangential derivatives.
Formula (1) still evaluates the same distribution.
On the quotient one cannot identify a derivative of a
single field with a distributional derivative inside
a completed product without including the corresponding
contact change.

To check composition insert the second current on a
slightly larger shell, keeping the differentiated
supports disjoint. It can be an exterior when first
using (1), with the sign of its order. Then use (1)
again on each resulting completed word. The output
is $T\mathbf q_2\mathbf q_1$, with the leftmost
charge outermost. This also gives a direct test for
every iterated contact. For intersecting current
tests use (1) on the inner insertion with the
other current among its ordinary labels. Keep the
full restricted jet of the other differentiated
test on terms in which that current is absorbed.
Use (1) again on the remaining terms where a
divergence insertion is still present.

With $\mathbf P_\nu(V_I;G)=(V_I;-\sum_i\partial_{x_i^\nu}G)$,
the exact identities are
\[
 \begin{split}
  T\{\mathbf q_\alpha,\mathbf q_\beta\}
      &=T\{\bar{\mathbf q}_{\dot\alpha},
                 \bar{\mathbf q}_{\dot\beta}\}=0,\\
  T\{\mathbf q_\alpha,\bar{\mathbf q}_{\dot\beta}\}
      &= a\,t^\nu_{\alpha\dot\beta} T\mathbf P_\nu,\qquad
                 T[\mathbf P_\nu,\mathbf q]=0.                    \tag{4}
 \end{split}
\]
They hold on the common domain and in disjoint
exterior readings. For the former use Common domain
(1)–(2) and the same normalization, undoing its
$\sqrt{2/a}$ and Weyl adjoint convention. For the
latter apply the last approximation in Contact
dimension §4 to the entire word, with both shell
orders and with the simultaneous derivative on the
exterior in the finite list. On separated words
the local identities are those of
[Physical brackets](physical-brackets.md), including
the translation action on all factors. Transfer the
simultaneous derivative to the exterior before taking
the approximations and back by translation invariance
of the completed product. This proves (4). Applying
(3) inside (4) gives the relations on the lower
arity operations with **all** intermediate jets.
It does not imply a separately vanishing coefficient
at each unprojected formal slot.

There is also a local formula for the defect of
differentiating one selected argument. Subtract from
the distributional derivative in that argument the
word with its field replaced by the filtered section
of the physical derivative. The difference is zero
away from collisions involving that argument. Use the
same proper-subset subtraction, always including the
selected label in the subset. In place of the current
slot and the other labels use just this list of ordinary
arguments and total weight $\sum_i w_i+1$. The
restriction costs $M^{|\alpha|}$ in exactly the same
calculation as in §2, so the resulting local fields
on $S$ have bound
\[
                \sum_{i\in S}w_i+1-4(|S|-1)-|\alpha|.
\]
The one-slot defect is zero. This gives an alternative
form of the translation in (4) in terms of single-slot
field derivatives and contact corrections. No
integration-by-parts identity for a chosen off-shell
representative at a collision has been imposed.
## 4. Using the same subtraction on a product field

We specify how to insert the common sphere product
of [Common product](common-product.md) also with
other overlapping tests. This matters because the
extension of a distribution to a diagonal alone
does not give its restriction there.

Let $A,B$ have dimension sum $d$. Write $C_s$ for
the measured local coefficient of Common product §1.
For fixed $s$ replace each point in the sphere test
by a smooth unit-integral test of radius $s^{1+\kappa}$
with sufficiently many vanishing moments. Call the
angular average centered at $x$ of the resulting
insertion $P_s(x)$. Choose $\kappa>0$ sufficiently
small as below. At fixed positive separation from
the other supports, in all completed readings
\[
        T(P_s,W;G)-T(C_s,W;G)=O_{G,W}(s^{1/2}) .                   \tag{5}
\]
$G$ here smears the center and any other arguments.
In the first term apply the original $T$ to the
two distributed positions and all the remaining
slots with the induced smooth joint test.
In the second term insert a single field via the
section, and integrate the center if it is a number.

We verify (5) to avoid a continuity assumption about
the point expansion with an internally coincident
exterior. Use Contact dimension (1) at the last
interior mesh $a_l\ge s$, order $u=d+2$ (rounding
up in the same parity if necessary). The shapes
after extracting their inverse mesh volumes cost
$s^{-C\kappa-o(1)}$ in the finite mesh seminorms
since $a_l/s=s^{-o(1)}$. Undoing their volumes costs
$a_l^{-8}$, so the exterior error is at most
\[
             C s^{u+1-d-3/200-C\kappa-\epsilon-o(1)}.
\]
A coefficient of weight $v$ after undoing the
single output volume costs
$C s^{v-d-C\kappa-\epsilon-o(1)}$. For an integrated
center put the derivatives of the shape convolution
on the field as in Contact dimension §4. Choose
$C\kappa+\epsilon<1/8$ and discard all terms above
$d$, with total error $O(s^{3/4})$. We obtain a
local coefficient independent of the exterior. For
a finite **smooth separated** detecting family its
readings agree with the point split to the same
precision. Indeed the Taylor error on the bumps
uses [Nested estimates (3)](nested-estimates.md) at
separation comparable with $s$, with gain
$s^{\kappa(K+1)}$ after imposing $K$ zero moments.
Choose $K$ large after $\kappa$ as there. The
detecting family can include compact smooth center
tests since they already separate the quotient.
Thus by Nested estimates (1) and a finite inverse
the measured coefficient differs from $C_s$ in
fixed coordinates by $O(s^{1/2})$. This argument
is uniform in the sphere direction before averaging.
The errors for a general fixed joint $G$ supported
away from center collisions follow by a finite
partition and a Fourier expansion of smooth tests
using the fixed finite seminorms in Contact dimension.
This proves (5).

For arbitrary $G$ let $\chi_h$ be a smooth function
one if the distance from the center to **any** other
slot is at most $h$ and zero if all are at least
$2h$. Use the following mixed subtraction:
\[
    T(P_s,W;(1-\chi_h)G)+T(C_s,W;\chi_h G).                         \tag{6}
\]
In other words the counterterm added to the distributed
test is $T(C_s,W;\chi_h G)-T(P_s,W;\chi_h G)$.
It is supported in shrinking neighborhoods of the
additional collisions. It uses only the already
measured binary coefficient, the original completed
prescription and the chosen lifts. In particular no
unknown finite product at the new collision is used
to define its own subtraction. For fixed $h$ the
difference from $T(C_s,W;G)$ is bounded by
$C_{h,G,W}s^{1/2}$ by (5). Apply the common signed
weights of Common product (1) in $s$, then take
$h\downarrow0$. The result is exactly
\[
                         T(\mu(A,B),W;G).                          \tag{7}
\]
It is independent of the choice of $\chi_h$. This
is an ordered limit. We make no assertion about an
arbitrary simultaneous choice $h=h(s)$. The same
argument applies to fixed higher arities with their
noncolliding shapes and to a finite succession of
product insertions.

Equation (7) and (1) give the extension at all
remaining collisions. On a product field the first
variation (2) is the sum of the two variations by
Common product (3). Additional coincidences use the
higher terms in (3) of this note. For example, for
a list of product fields one can insert the binary
coefficients first and then apply the subset
formula. This has the same result as evaluating
(6) with an extra current and its differentiated
test, taking the prescribed limits and using (1).
No extra independent finite part is chosen for
the current. Iteration gives (4) on this common
prescription as well. The filtered associator in
Common product is a homotopy of **local field**
maps. On inserting any of its fields next to
further coincident labels one still uses (1).
It would in general be incorrect to keep just
the singleton action there.

Thus all formulas use the same selected lattice
trajectory and the same ordinary-field subtraction.
The procedure specifies contact operations by
measurements, including the vacuum row. It does not
evaluate the nonperturbative lowering matrix elements
of the singleton operation.
