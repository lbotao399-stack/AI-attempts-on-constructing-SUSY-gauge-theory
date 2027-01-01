# Two nonzero products of local translation descendants

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Assume the selected AP hypotheses of
[Translation square](translation-square.md) and the physical
comparisons and existing list results of
[Translation obstruction](translation-obstruction.md). With the
normalizations there we prove
\[
                     k\ne0,\qquad l\ne0 .                           \tag{1}
\]
Neither assertion requires a nonzero condensate or the value of
either ordinary product at dimension fourteen. They refer to
products in the complex with two translation generators. We do
not identify the physical product on a cut with a perturbative
product by an arbitrary linear equivalence of charges.

## 1. The top comparison for a product with forms

Both coefficients are determined by passing to the top filtration
on the **total** complex in Translation square (2), since the
targets $tX,tC$ are at that filtration and the primitive
ambiguities there vanish already at the top. In particular the
unit term in the first equation drops out. Work on this top
throughout the calculation. Write $j$ for the interior scale,
$M=a_0/a_j$, $U_j=M^{-4}I_j$ on ordinary fields and use the
compact intertwining of [Three spinors](three-spinors.md).
Use the matrices and phases of Translation obstruction §1.
On a form of degree $a$ use the physical identification
\[
            W_j=(\gamma_j M/\alpha_j)^a U_j,\qquad
    \frac{\gamma_j}{\alpha_j}W_j^{-1}D W_j
                   =\partial_j+\theta_i P_{i,j}=D_j .              \tag{2}
\]
In particular $\partial_j$ is the rescaled charge, and the
$P_{i,j}$ are the rescaled translations. A product which
preserves the sum of the form degrees has no extra factors
from (2). Replacing the units of any of the three lines by
nonzero constants does not affect (1).

Here is the comparison we need. Evaluate on bounded **full**
$D_j$-closed lifts of the two lines $S,X$ in moving coordinates.
Take the top after the evaluation. Modulo a $D_j$ boundary there,
the transported product agrees to $o(1)$ with the thin bilinear
expansion below. When the input components converge to free
jet representatives, the latter tends at the assigned original
output dimension to the ordinary product of the highest jet
components. Exterior generators move to the left with the
Koszul signs.

Take smooth radial unit profiles $g$ on an annulus and $h$ in
a sufficiently small ball about zero with a fixed separation.
Use the following average with physical fields $A,B$ and a
fixed smooth center test $f$, beside separated exteriors:
\[
 \int dz\,du\,dv\ g(u)h(v)f(z+v/M)\,A(z+u/M)B(z+v/M).              \tag{3}
\]
On changing the center to $y=z+v/M$, the relative displacement
$(u-v)/M$ is radial, in an annulus of fixed scaled radii. Thus
the expansion about $y$ is a radial average of sphere expansions.
Use the unit throughout, discarding its coefficient only on
passing to positive output dimensions.

**The comparison in fixed coordinates.** Give each input its
full assigned filtration bound and the output their sum. At
fixed weight and form degree let $d$ be the corresponding
assigned original output dimension. Expand through $d$ even
on lower components. For an original input pair of actual
dimension sum $d-b$ the expansion differs from $m$ by a Hom
boundary on these full cuts and an error
\[
                       O(M^{-1-b+\epsilon}),\qquad\epsilon=1/100.    \tag{4}
\]
The boundary must be used on the entire closed inputs. It need
not be a boundary filtered by their smaller subcuts.

For clarity, in the annulus argument of
[Filtered multiplication (1)](filtered.md) on the total complex
of Translation square §1 use the assigned output order at
every entry. The error on this input over a dyadic interval at
radius $r$ is $O(r^{1+b-\epsilon})$. Indeed the descendant has
original sum at most $d-b+1/2$ and is expanded through $d-1/2$
with an integrated length factor $O(r)$. On varying an input
its assigned bound and actual size both increase by at most
the same amount, with the assigned increase exact. This applies
also to the simultaneous translations, using the differentiated
exterior argument there. Thus the defect bounds apply to the
individual entries even though the Hom differential couples them.
Sum from the given radius down to a variable cutoff tending to
zero using a fixed dyadic grid and two partial end intervals.
The errors converge absolutely with the indicated bound since
the moving last partial interval has vanishing cost. Take the
same linear finite part in that cutoff as for $m$. For the
terminal product this is $m$ also on lower components since
the coefficients above their actual sum vanish in the limit.
The finite part of the summed homotopy exists in the finite Hom
space and its differential gives the boundary. One can average
over the starting radii before this operation, using the same
terminal cutoff. This proves (4).

For a component of original dimension $v$ the input lift costs
$C M^{-v+2\epsilon}$ by [Ring (5)](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md).
On the top of dimension $d$ the inverse costs $C M^{d+2\epsilon}$.
The forms in the errors preserve total form degree. Thus (4)
costs $O(M^{-1+7\epsilon})$ after summing all the lift components,
including the lower ones. The boundary on closed inputs is an
output boundary and remains one after passage to the top and
(2). Using the plain power bound on the omitted positive
Taylor orders alone would have lost the crucial factor $M^{-1}$.

**The thin expansion of (3).** Use
[Expansion Theorem 2](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md)
with a smooth unit output bump whose positive moments vanish
through an order $K$ larger by ten than all dimensions in
use, obtained by adding derivatives of a unit bump. In (3)
Taylor expand $f(z+v/M)$ about $z$ through $K$. At order $a$
apply that theorem to the two disjoint shapes $g(u),v^Ih(v)$,
$|I|=a$, through $d-a$ with the zero-target convention below
the first field. For the remainder and all orders with $d-a$
below the first field, one can use Expansion (2) on the individual
points before integration. For example a component of original
sum $v$ has lift size at most $C M^{-v+4\epsilon}$ and
connected reading bounded by $C M^{v-w_0+\epsilon}$ before
that factor, where $w_0$ is the first output dimension. Thus
$a\ge d+1-w_0$ already suffices. For the retained terms the
thin theorem costs at most $C M^{-d-1+3\epsilon}$ after the
Taylor factor $M^{-a}$, uniformly on the finite tests.

The output bump can be removed on these smeared readings:
move it onto the smooth center test and Taylor expand,
using its moments and Ring (5) on the bounded normalized
output. With the stated $K$ this costs less than the last
error. Move each derivative of $f$ to the output field
with its distributional sign. In normalized coordinates
this is a product of $a$ bounded normalized translations,
since $M^{-a}$ is present. Fixed separating tests on this
cut, followed by the inverse bound above, give $o(1)$
in normalized coordinates. Here each thin field is the
unit-profile insertion of $U_j$, accounting for $M^{-4}$
in its definition. For bounded arguments tending to free
jet representatives the free graphs have no contractions.
Their sum at order $d$ is the ordinary product for pure
top representatives. Terms with $a>0$ have output order
$d-a$ before the translations and are zero on those
representatives. This proves the comparison for the
lifts used below, whose limits in thin coordinates are
homogeneous free representatives. All smooth shapes in
this argument form finite lists.

## 2. Lifts with bounded coefficients

Use [Translation obstruction (3)](translation-obstruction.md).
For the full lifts use the same pair splitting on the whole
filtered space as in [Three readings (1)–(3)](three-readings.md).
There is still a bounded $h_j$ with
$\partial_j h_j+h_j\partial_j=1-e_j\pi_j$. The residual complex
now has its lowering arrows. Indeed the sources, divided images
and final section still give a basis, and the last summand is
an invariant subcomplex. All limiting pair splittings can be
chosen homogeneous in the original top, with free survivors
represented by the specified jets. In particular the two
columns for $S,X$ are closed on the full filtered complex.
Choose their limiting representatives in the list cohomology
to be
\[
                     A_m=B^m S,\qquad m=0,1 .
\]
In this section the subscript is an integer. In the second
case this changes the units of $X$ since $J_1J_2-SB/2$
restricts to $BS/2$. For the target $C$ choose $A_2$.
Use the common-axis injection of
[Localization §§1–4](../overlap_quantum_supercharge_rigidity_20261229/localization.md)
on these grades. Each $A_m$ here is nonzero: its restriction
is $\beta^{2m}\gamma_1\gamma_2$ and the supplied list action
kills it. An incoming list boundary would require one ghost
and $2m+1$ even letters at $N=4m+2$, leaving no derivative for
that ghost. We use $\beta$ in this paragraph as the even axis
coordinate, distinct from the filtration.

Solve the degree-one and degree-two descent equations using
$h_j$ on the successive residuals with the signs of Translation
square (1). Their final projections vanish in the full assigned
cuts by its table. This gives bounded full closed lifts for (2).
In the limit their coefficients represent the following classes
in tree cohomology:
\[
    A_m,\qquad a_i^m=B^m J_i,\qquad
                       b^m=\frac{2m+1}{2(m+1)}B^{m+1}.             \tag{5}
\]
Here the homotopy can be chosen with these preimages. To verify
this using the supplied list identities, put
$R=p_1J_2-p_2J_1$. On the axis $J_i=\beta\gamma_i$,
$B=\beta^2$, $S=\gamma_1\gamma_2$ and
$R J_i=-(p_iB)S/2$. Thus
\[
 D_{\rm list}(B^mJ_i)=p_i(B^mS),\qquad
 p_1(B^mJ_2)-p_2(B^mJ_1)=(2m+1)B^mR,\qquad
 D_{\rm list}B^{m+1}=-2(m+1)B^m R .
\]
The two nonzero doublet images and the two nonzero scalar
images in these equations are independent by spin and order.
Use these sources among the chosen list pairs. The bounded
homotopies converge to their inverse there and kill the tree
images, as in Translation obstruction §1. This proves (5)
with representatives of the declared original dimensions.
It requires no rate for the convergence of the thin products
relative to $\alpha_j$.

## 3. Projecting the result

For the two products through the total top, let
$R_0+\theta_i R_{1,i}+t R_2$ be a closed output in the
normalized coordinates. On the top use the bounded row
\[
  \pi_j\left(R_2+
       \operatorname{curl}_P h_j(R_1-P h_j R_0)\right),
          \qquad \operatorname{curl}_P a=P_{1,j}a_2-P_{2,j}a_1 .     \tag{6}
\]
Here $P h$ has the two components $P_{i,j}h$.
Indeed first subtract $D_j h_jR_0$, then add
$D_j(\theta_i h_j(R_1-P h_jR_0)_i)$. The lower coefficients
are removed since their projections vanish in these two cuts.
The row kills $D_j$ boundaries by the uniqueness argument of
Translation square §2 applied on the top. It is a bounded
linear functional also on approximate data. Thus it can be
applied directly to (3) by §1.

In the limit the first two coefficients of each product vanish
in tree cohomology: on the axis they contain either $S^2$ or
$S J_i$. Consequently the limiting homotopy in (6) kills
them. The remaining coefficient of the product of the lifts
of $A_m,A_n$ is represented on the axis by
\[
 A_m b^n+b^m A_n-a_1^m a_2^n+a_2^m a_1^n
      =-\frac{m+n+2}{2(m+1)(n+1)}\,B^{m+n+1}S .                   \tag{7}
\]
The minus sign in the first mixed product comes from the
second exterior generator passing an odd coefficient. Use
only $(m,n)=(0,0),(0,1)$ here. The limiting readings are
$-1$ and $-3/4$ in the moving $A_m$ units. By (6) they are
limits of the **physical** coefficients in those moving units.
The changes of units, including the form factor in (2), are
invertible at every sufficiently late level. Hence the fixed
physical coefficients cannot vanish, proving (1). We assert
no fixed-unit numerical value for either coefficient.

With $\xi\ne0$, (1) and Translation obstruction (2) leave a
single equality to check when using the descent test:
\[
                         p=0\quad\Longleftrightarrow\quad l u=\Delta .
\]
In particular the equality would require nonzero $u$. This
calculation does not determine the equality, or the relative
units of a secondary source and a specified microscopic odd
polynomial. It supplies physical nonvanishing of the two
descendant products without a perturbative matching of the
ordinary quantum product.

[Tests](test_np_descendants.py) cover the signed product,
the bounded output row, radial moment cancellation and the
losses in (4).
