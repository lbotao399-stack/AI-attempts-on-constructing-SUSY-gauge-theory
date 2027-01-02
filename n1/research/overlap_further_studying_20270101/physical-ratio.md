> **Archived draft, 2 January 2027.** Physical conclusions and self-assessments are withdrawn pending verification. See the [scope audit](AUDIT.md) before using this note.

# Fixing the ratio of the physical products by translation descendants

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the same physical four-AP
family, ground-state subtraction, component $q$ and product
as in [Fourth weight](fourth-weight-lift.md). We use the
supplied product on the formal side. We give a comparison
of its action by $S$ with the separated representative that
occurs in [All losses](all-losses.md). It is important here
that the two product prescriptions have not just been
identified on generators.

## 1. A relation in fixed physical units

Take arbitrary fixed nonzero graded units $S,X,C=C_4,Z$
with $S$ the measured chiral mass. Use the homogeneous
measurements of [Translation square (2)](translation-square.md)
and [First arrow §1](first-arrow.md):
\[
    X^2=p Z,\qquad S C=u Z,\qquad
    [\widehat S^2]_{\rm top}=t k X,\qquad
    [\widehat S\,\widehat X]_{\rm top}=t l C .
\]
The last two formulas use the total complex with
$d=q+\theta_1 p_1+\theta_2 p_2$ and $t=\theta_1\theta_2$.
The brackets are the homogeneous classes after removing
lower-form boundaries as in Translation square. The
nonzero scalar $\xi$ in the **full** square has lower
filtration and does not occur in this homogeneous formula.
In these units we get
\[
           \boxed{\quad k p=-4l u\ne0.\quad}                        \tag{1}
\]
This is an equality of physical readings, independent
of the four line choices. In particular one can choose
the two higher bilinear units without using $p$ or $u$:
\[
               X_*=-kX,\qquad C_*=\frac43 k l\, C .
\]
Then $k_*=-1,\ l_*=-3/4$ in these units and
\[
                         X_*^2=-3 S C_*\ne0                         \tag{2}
\]
on the physical diagonal cohomology. Both sides die
in the final cohomology by Fourth weight. We give the
comparison since the small absolute error of a tree
limit would not suffice to give this ratio.


## 2. The separated action of the mass

In this section only, work on the supplied algebra on
invariant jets and use the supplied differential at
formal parameter $\eta$. Use the same letter and
charge conversion as [Quantum charge §1](quantum-q.md).
Write $M(\eta)$ for the representative of
[Separated §1](separated.md), taking the displacement
$(1,0)$ for the left input and zero for the right.
For $S$ on the left read the component of output
grade $N_{\rm right}+2$. This gives an operator $L$
on the right jets commuting with the differential.
Each term is finite order on its input letters.
In fact the right spectators have **no translation**.
At coefficient $a$ this operator has ghost shift two,
even loss $a$ and total length shift $2-a$.

We claim this action is homotopic to the action of
the mass from the supplied marked product in
[Quantum-BPS-Ring §4](https://github.com/lbotao399-stack/Quantum-BPS-Ring/blob/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift/research/04-complex-and-products.md).
We use the chain identity and the pure left forest
rule of that input, with the specialization explained
in [Pure extensions §1](pure-extensions.md). On a
pure ghost mass on the left the marked action at
order $a$ has two positive ghost coefficients and
only $a$ even derivatives on the right. Both
actions start with ordinary multiplication by
the same $S$.
Choose $M$ through the first two orders as in
[Separated square §1](separated-square.md), then
extend by Separated §3. It uses the single join,
then disjoint double joins plus a normalized
kernel of order at most three. In the latter
one may omit terms not selecting the left input:
their sum is the value with unit left argument
times the translated left word, and is zero
by normalization. Equivalently normalize any
primitive by subtracting its restrictions to
unit arguments times the other translated
factor at the tree differential stage. This
subtraction commutes with the tree differential
on the invariant inputs.

The single join on $S$ must use one even
argument on the right. For the double join
both must be even. In the remaining kernel
the loss is two, so at least two right
arguments are even. One left ghost is selected
and the order bound leaves no other arguments.
The one new output is a ghost by the ghost
count. The spectator ghost of $S$ can be
translated, but the unchanged letters on
the right stay fixed. Thus through order two
this action too is pure in the sense of
Pure extensions §2. In making the output grade
projection the spectator weight on the right
cancels on the two sides. Hence that projection
does not introduce a dependence of the kernels
on these spectators.

At order one the difference is a closed
pure coefficient. The vanishing
$H^2(\mathfrak l,\mathfrak g;\mathfrak l)=0$
of [Two-chart descent §5](all-jets.md) gives
a pure primitive. Subtract its commutator
with the **full** charge. At order two the
remaining difference is still pure by the
commutator inclusion of Pure extensions §2,
and is closed for the tree differential. The
degree in its ordinary current complex is
$-6$, below $-2$ for two derivative slots.
It is exact by Pure extensions (2). These
comparisons are on invariants by faithfulness
of the pure symbols as proved there.

Beyond order two no purity of the separated
representative is needed. At the next differing
order $a$ the difference is tree closed, has
finite order on letters and has length shift
$2-a<0$. Indeed previous primitives have
finite order, and composition with a fixed
coefficient of the charge keeps finite order.
For a symbol of order $m$ with $l=m+2-a$
outputs the relative vanishing of
[Relative §3](../overlap_quantum_supercharge_rigidity_20261229/relative.md)
applies since $l<m$. The descent in order in
§4 there uses this inequality, with no need
of ghost shift one for this step. Subtract
the commutator with a lift of the primitive,
then repeat. Grade and ghost shifts can be
projected throughout. This proves the stated
homotopy to every fixed order. It specializes
at $\eta=1$ on each input since the loss
is $a$ also on its primitive. For (1) only
the comparison through order two on the
indicated detector would suffice.

## 3. A ratio on the moving physical lines

Use precisely the product file units of the
supplied [Proposition P1](https://github.com/lbotao399-stack/Quantum-BPS-Ring/blob/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift/research/04-complex-and-products.md).
The three leading representatives in those
units are proportional to $A_m=B^m S$ of
[Descendant products §2](descendant-products.md)
with factors $\lambda_0,\lambda_1,\lambda_2$
satisfying $\lambda_1^2=\lambda_0\lambda_2$.
Indeed the leading factors on the mass in
that convention are $1,-\operatorname{tr} b^2,
(\operatorname{tr} b^2)^2$ with the manuscript
sign of $C_4$. The common trace and color
conversion does not affect this equality.
In particular the first-partner $X$ used in
Fourth weight (1) must be doubled for this
calculation, and the mass in its original
component convention must be halved.

In $M(1)$ the measured scalar component of
the square of the second representative is
the product-file class by [Separated square (1)](separated-square.md)
and [Detector](detector.md): the same boundary
annihilator reads $3$ on both and the scalar
line has dimension one. For the product of
the first and third representatives use §2.
Therefore in the supplied complex the two
nonzero $M(1)$ products have ratio $-3$,
also after dividing the three representatives
by their $\lambda_m$.

Apply [All losses (3),(6)](all-losses.md)
through grade twelve. There are no adjacent
supplied cohomology positions at the input
or output grades. Take actual cycles in the
rescaled basis tending to the three normalized
representatives by projection as in §5 there.
Project also to the rotation scalar. Transport
them back to moving coordinates, multiplying
the input of index $m$ by $h^{2m}$ in undoing
$H$. This last normalization keeps them bounded:
at $N=4m+2,r=2$ the maximum even count is
$2m$. In count $2m$ they tend to their leading
terms, and every smaller count vanishes in
the limit. The near-identity changes in
All losses §3 preserve these limits. Their
limiting tree classes are exactly $A_m$.
In particular in the bounded line projections
of Descendant products §2 their ratios to
the chosen moving units tend to one.

All three inputs are already closed under
the full reduced charge by the absence of
lower targets from two ghosts. At left scalar
positions the rotational conjugations of One
chart §4 drop out and the dilation factors
cancel in each product. The physical comparison
of One chart §5 applies here to the $S,C$
channel as well: use the same radial density
and homogeneous closed lifts of dimensions
three and eleven in Descendant products (4).
Their sum is fourteen, so the output cut and
the exponent of the error are identical.
The changes on the output line are common
to both readings. The two input normalization
factors have product $h^4$ in either channel.
Thus, writing $p_j,u_j$ in the moving
$A_0,A_1,A_2$ units with any common unit
on the output,
\[
                    \frac{p_j}{u_j}\longrightarrow -3 .             \tag{3}
\]
For division in this argument one can first
use a fixed annihilator transported on the
**rescaled** quotient, with a nonzero limit
on the denominator by P1. The errors in the
physical comparison still tend to zero after
undoing any of these finitely many powers
of $h$. This proves in particular $u\ne0$.
One cannot infer (3) by division of the two
zero limits in unrescaled absolute units.


## 4. Eliminating the moving coordinates

For the same three line units use the independent
descendant limits of [First arrow (4)](first-arrow.md),
$k_j\to-1,\ l_j\to-3/4$. They apply to our
units by the line comparison in §3. The
charge and form normalizations in those
descendant measurements are kept exactly
as there. The coordinate rules of (3) there give
\[
                  \frac{k_j p_j}{l_j u_j}
                            =\frac{k p}{l u} ,
\]
since both numerators before division acquire
the same factor $\sigma_S^2\sigma_X/(R_j^2\sigma_Z)$.
Using (3) above proves (1), and substituting
the new units gives (2). This also simplifies
two earlier expressions:
\[
       l u-k p=5 l u=-5 k p/4,\qquad
       d_1Y_{\rm fixed}=-\xi\,\frac{d_{\rm tr}}{5l u}\,X
\]
where $d_{\rm tr}$ is the top translation
obstruction of that fixed source as in
First arrow (1). In the units of (2)
one can use exactly $\rho=1/3$ in
[Fourth weight (4)](fourth-weight-lift.md),
with all sources built in those units.

A further physical consequence is the action
on the source pair itself. In the secondary
units there, $d_1 U=-\xi C$ and
$d_1 W=-\xi X^2$. Since $d_1$ commutes with
$S_0$ and is injective on the line of $W$,
\[
                    S_0 U=(u/p)\, W .                              \tag{4}
\]
This is $-W/3$ in the units of (2).
Consequently at weight four the two target
lines and their source lines are actual
two-element mass columns already on the
diagonal, and the first lowering identifies
them up to the common scalar in matching
column units. This excludes the alternative
of two isolated length-one columns at that
weight.


## 5. The next three half steps

The assumptions (a),(b) used in
[Immediately above four](above-four.md)
are supplied on each required cut by Two
scales §4. Use the rank certificates in §2
there and the minimum-cost vanishing in §4
there, with their stated integer conventions.
At $9/2$ just the two sources remain on the
diagonal. They both have nonzero outgoing
first images by Fourth weight. At five the
diagonal is empty. At $11/2$ only the
characters from ghost counts six and seven
can remain. The physical action of $S$
has character two and is invertible on
the final cohomology since $S^2=\xi$ there.
Neither of these characters has its partner
at that left weight. Therefore the physical
cohomology through $n=11/2$ is still the
span of $1,S$ with the extension in
Fourth weight (5). This uses the supplied
finite ranks only as bounds. No rank at
an untested higher grade was extrapolated.
