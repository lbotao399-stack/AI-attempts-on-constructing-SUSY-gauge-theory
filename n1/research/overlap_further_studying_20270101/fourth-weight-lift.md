> **Archived draft, 2 January 2027.** Physical conclusions and self-assessments are withdrawn pending verification. See the [scope audit](AUDIT.md) before using this note.

# The physical square at dimension fourteen and the three low liftings

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Author result pending independent review. We take the massless
four-AP limits, charge and product of [Common domain](common-domain.md)
and [Common product](common-product.md), in that order of limits
and with the same subtraction. We use the separated square
$\xi>0$ of [Magnetic transfer (9)](magnetic-transfer.md).
All assertions about the local complex use the increasing
union of physical field cuts with its filtration. We do not
take cohomology after a Hilbert space closure of the image.

**Result.** In the fixed graded lines write $S=C_0$,
$X=C_2$, $C=C_4$ up to their nonzero line conversions.
At dimension fourteen $X^2=pZ$ on diagonal cohomology
has $p\ne0$. In the moving input and detector units of
[Slot transfer (2)](slot-transfer.md) its measured value
divided by $h^2$ tends to $3/4$. The first lowering has
rank one in each of the three positions
\[
   (10,5)\to(6,2),\qquad (14,5)\to(10,2),\qquad
                         (16,7)\to(12,4).
\]
With the physical sources specified in §4 each coefficient
is $-\xi$ in its corresponding target units. Through left
weight four the cohomology consists of $1,S$, and
$[S]^2=\xi[1]$. No relative normalization between $C$
and $X$ is needed. In particular we have no need to set
the physical number $p$ in unrelated fixed units equal to
a formal structure constant.

## 1. Same filtered charge in the new measurements

Use the columns of [Matched powers §6](matched-powers.md)
and [Dual probes §§4–5](dual-slots.md). Include the unit
throughout the exact cancellation. At every fixed cut
the change from [Long window](long-window.md) is the
identity up to $O_*(g)$, on the same sections. Indeed
mixed tests by the old and new columns have the common
free comparison as in Dual probes §3. Use one fixed
nondegenerate free matrix to solve for the changes and
include the empty probe. The compact corrections have
the same bound. The new cancellation and the old one
are related on the surviving space by projecting the
new inclusion into the old reduction, using the
physical change between the full coordinates. This
is an exact chain map. Its difference from the
identity is $O_*(g)$ and it has a bounded inverse
on every fixed cut. To compare a version on the
quotient by constants, first compare the two exact
cancellations on the unit extensions, or project
modulo the unit on both sides. No map into a
positive graded line depends on the choice of a
section of that quotient.

Consequently [One chart (1)](one-chart.md) and
[Slot transfer (1)](slot-transfer.md) apply in
these coordinates. For the integer estimate use
Dual probes §§4–5 and the exact grade restriction
[Filtered charge (5)](filtered-charge.md).
The only possible unit entries from a positive
reduced input have the wrong integer, so are
$O(g^\infty)$, and the unit itself is closed.
For the size estimates conjugate on each grade.
The new nonzero scale $s_j$ read on $Z_v$
differs relatively by $O_*(g)$ since $T_{j,\rm gr}/s_j$
in the original units is $\delta+O_*(g)$ and that
entry of $\delta$ is nonzero. At the current entry
defining $h$, each of the two positions has just its
one copy by the same lemma as in Slot transfer §1.
In particular $|h|=g^{1+o(1)}$ still holds from
both sides. The diagonal cohomology table and
ranks used below are those of [Two scales §4](two-scales.md)
through $N=16$ on this physical complex. No
all-grade identification of the diagonal
differential is being inferred here.

## 2. Reading the two positions at all output grades

Use the product of [One chart §§3–4](one-chart.md),
including its prescribed radial densities. Test 1
of Slot transfer holds unchanged. In detail,
the physical Ward identity is on the full fields,
also with a number added to either input, and
$q$ kills the unit. Apply the Taylor and fixed
exterior estimate of One chart §3 with the new
columns, at $w=N+r/2$ with $r$ the sum of the two
input ghost numbers. The same bounds apply since
the forward and inverse weight estimates are
unchanged. For $w>0$ a numerical output is killed
by projection at the positive grade and can be
subtracted. At $w=0$ take the actual mean. There
is no incoming diagonal ghost number to the unit.
Thus the exact inclusion and projection in Dual
probes §5, with the integer estimate in §1 above,
give the chain identity of One chart (3) up to
$O(g^\infty)$. This passage uses the exact
cancellation before division by $s_j$. At the
scalar input $(6,2)$ its diagonal cycle is already
closed, since the first lower target has negative
ghost count. One chart §5 gives precisely the
comparison with the physical graded product up
to an actual boundary and $O(g^\infty)$. This
argument holds on bounded sets of cycles, even
if their representatives vary with $j$.

We verify the two selection bounds in
[Invariant order §6](invariant-order.md) for
this specific product. The following steps
are equations through the two sizes, modulo
$O_*(g^3)$.

1. First use a fixed center test $f(z)$ in
   One chart (2), writing the two positions as
   $x,y$ in mesh units. The inclusion of
   either input in the columns is its free
   one-letter inclusion with changes satisfying
   $k+l\le3a$ at size $a$. Use Dual probes (5)
   and undo the compact change of §4 there
   in the appropriate direction. In the
   separated measurement use Matched powers §1.
   A cross contraction of an active output
   with an unselected letter replaces one output
   by one extra input. Two active ends cost fewer
   slots. A cross contraction of two unselected
   letters is zero: these are precisely the free
   $b,c$ representatives with vanishing free
   lines on disjoint supports, as in One chart
   §3. The unselected factors left are full
   unrestricted Taylor series at $x$ and $y$.
   In particular there is no pairing inside an
   original word in this application of the rule.

2. Apply [Physical decoder (2)](physical-decoder.md)
   at **each** output weight. It has the bounds
   of the proposition there and leading map
   $\pi$. Composition preserves the count by
   the reuse calculation of Selected lifts §2.
   When an input to that decoder is an unchanged
   Taylor factor which becomes selected, keep
   its Taylor series inside the kernel. On
   unselected factors there is no truncation
   depending on an intermediate total weight.
   Indeed the decoder shifts only upwards
   from its unrestricted input weight to the
   top row. This is the same reason as for
   (8) of Physical decoder. Its scalar row
   returns the actual mean.

3. Restore $f(z+y/M)$ by Taylor expansion
   as in One chart §3. The term with $k$
   derivatives at desired physical weight
   $u$ reads the previous step at $u-k$.
   All lower components of **that** expansion
   are killed by the top projection after
   $k$ derivatives, since an individual
   derivative raises the filtration by at
   most one. The product of $k$ derivative
   matrices thus uses only their top shifts.
   The resulting operation, summed over $k$,
   is Dual probes (3) with vector $-y$.
   The sign comes from moving test derivatives
   to the fields. The unit derivative is zero
   also before taking the top. Consequently
   this step still has the count bound, and
   the unchanged factors are now free quotient
   translates at $x-y,0$.

4. Return to reduced coordinates for the
   prescribed output. For left weight $n$
   the reduced projection at grade $N$
   kills lower physical weights than
   $u=N+r/2$, since $u+n=3N/2$ and the
   projection preserves the $\beta$ filtration.
   Thus one uses only the weight-preserving
   part of $J^{-1}$ in Dual probes (5),
   followed by $\pi_0$. Selecting this part
   is a condition on the change on the
   selection alone. The remaining projections
   can equally be taken after $\pi_0$: that
   projection and $J$ preserve the compact
   labels, and $N,r$ are then determined
   by the physical weight and left weight.
   The unchanged translated representatives
   become holomorphic Taylor series by
   Dual probes §5. They preserve ghost number,
   so restriction to total ghost change zero
   is again a condition on the selection alone.
   The unrestricted output grades retain the
   **whole** holomorphic Taylor series. For
   each actual row only a finite part is used.
   The error of the exact cancellation compared
   with (5) there is $O_*(g^3)$ on bounded
   inputs and measured coefficients.

5. Finally use the rotation and dilation in
   One chart §4 on the two inputs and output.
   These are free letter automorphisms
   depending smoothly on $x-y$ on the support.
   The unchanged factors therefore become
   the Taylor series at $(1,0),0$ before
   testing any position distributions. The
   test on the affected factors includes
   all the remaining smooth multipliers.
   This proves the desired estimates
   **before translation** in the sense of
   [Separated §1](separated.md).

## 3. The physical measurement, including the boundary quotient

At a positive loss $m$ of even letters the ghost
number is unchanged, so the length change of a
selection satisfies $k-l=m$. At first size
$k+l\le3$, hence $k\le2$ for loss one and
$k\le m$ for larger positive loss. At second
size $k\le6$ independently of the words or the
loss. Consecutive differences on invariant
blocks force a selected letter in every block.
Thus §2 gives exactly the bounds in
Invariant order §6, including its possible
complete contraction at first size. That result
and its §5 now give test 2 of Slot transfer. In
particular the argument controls the charge
correction by the product chain equation on
invariant inputs. A formal action on colored
letters of an interacting supercharge is not
a premise.

Apply [Slot transfer §§3–4](slot-transfer.md).
The only algebraic comparison used there is on
the two indicated loss orders and the supplied
finite diagonal ranks. To specify the detector,
use its actual scalar cycle $x_j$ of (4) at
$(6,2)$ and its bounded row $F_j$ annihilating
**actual** boundaries at $(12,4)$ in the same
coordinates. Transport any intervening grade
change on the vectors and the row inversely.
The row is constructed by projection off the
independent images of the tree columns and
the lifted list columns of [Physical test §2](physical-test.md).
Here the $O_*(g)$ accuracy there and in Slot
transfer §4 is retained under §1 since the
columns can be transported by the exact
near-identity chain equivalence. On the product
the two image coordinates at even counts four
and three are removed by the actual incoming
complements in that proof. The remaining two
upper components cost $O_*(g^3)$ and all lower
components cost $O_*(g^2)$. Thus the error
from replacing the actual row on the latter
by its leading part is $O_*(g^3)$. With the
comparison of §2 this gives
\[
 F_j\big([\mu_{\rm gr}(x_j,x_j)]\big)
               =h^2\big(3/4+O_*(g)\big).                           \tag{1}
\]
The coefficient uses the supplied normalization
in [Separated square (1)](separated-square.md).
No series of loop corrections to the lattice
charge is used to define the physical product.

For clarity choose any fixed nonzero graded
units $X,Z$ and let $U_j$ denote the full
identification of graded cohomologies from the
moving coordinates to the fixed ones. Put
\[
     U_j[x_j]=a_j X,\qquad b_j=F_j(U_j^{-1}Z).
\]
The $a_j$ here is a line coefficient, unrelated
to a lattice spacing. Both numbers are nonzero
eventually by (1) and the one-dimensional
table. The exact left side in (1) is $a_j^2 p b_j$.
Consequently the following determination of
$p$ uses only linear charge projections for
the conversions, with no product in those
conversions:
\[
           p=\lim_{j\to\infty}\frac{3h^2}{4 a_j^2 b_j}\ne0 .        \tag{2}
\]
Indeed $a_j^2 p b_j$ is eventually nonzero and
the ratio of (1) to $3h^2/4$ tends to one.
This proves existence of the limit without
assuming convergence of either conversion
separately. Equivalently use $X^2$ itself as
the graded unit $Z$ from now on. The argument
measures the physical dimension-fourteen
coefficient after the lower subtractions and
the quotient at that dimension. It does not
estimate a small instanton signal by subtracting
two $O_*(g^3)$ errors. The latter are small
compared with $|h|^2$ and can be much larger
than a first lowering.

## 4. The physical source equations

Take fixed units with $X,C$ closed lifts of
dimensions seven and eleven, and let
$Z_{\rm sq}=\mu(X,X)$, a closed lift of the
nonzero graded unit just proved. Let $L=\mu(S,-)$,
$N_X=\mu(X,-)$ and use the homotopies of Common
product §3 and [Weight four §§1–3](weight-four.md).
To avoid conflict with $h$ of (1), write $H_S$
for the odd homotopy there, so that
\[
       \{q,H_S\}=L^2-\xi,\qquad
       \{q,K\}=L N_X-N_X L,\qquad q w_X=L X .
\]
These identities hold on the physical complex.
For the first use the common-subtraction
primitive of [First physical lift (1)](first-physical-lift.md)
and the associator, with strict unit as there.
The second uses the graded commutation of
left multiplications. The last uses the absence
of a class at the prescribed cut of weight two.
The shifts of $H_S,K$ are at most $11/2,19/2$
in engineering dimension and $w_X$ has dimension
at most $19/2$. Write
\[
          Y=H_S X-Lw_X,\qquad W=\mu(Y,X).
\]
The physical Ward identity on this product
gives
\[
                   qY=-\xi X,\qquad qW=-\xi Z_{\rm sq}.             \tag{3}
\]
The dimensions on the sources are at most
$25/2,39/2$. In particular for the product
source and arbitrary independent target unit
$Z$, the graded lowering coefficient is
$-\xi p$. There is no term involving $qX$.

Write $[S][C]=u[Z]$ on the diagonal and
$\rho=-u/p$. Both are fixed numbers and the
denominator is nonzero by (2). Choose $v$ with
\[
                   qv=LC+\rho N_X X,\qquad w(v)\le27/2 .
\]
This needs only downward elimination from
dimension fourteen. The top class is zero by
construction and the smaller allowed positions
at left weight four and the same character
have zero diagonal cohomology by Two scales
and [Physical, Theorem 9](../overlap_quantum_supercharge_rigidity_20261229/physical.md).
In particular the primitive does not require
the unknown ranks of the two weight-four
lowerings. Put
\[
                  U=H_S C-Lv+\rho(N_X w_X+KX).
\]
It has dimension at most $33/2$. Its charge is
\[
 \begin{split}
 qU&=(L^2-\xi)C-L(LC+\rho N_X X)
              +\rho(N_X LX+L N_X X-N_X LX)\\
   &=-\xi C .                                                       \tag{4}
 \end{split}
\]
The sign in the last term of the first line
uses $K$ odd and $qX=0$. This argument also
allows $u=0$.

Each source in (3)–(4) has a nonzero diagonal
class at its upper position. If its leading
term were exact, subtract the corresponding
boundary and pass to the reduced complex.
The allowed source grades then drop by at
least four by the character and left weight
constraint. The indicated right side would
have to be exact at its own diagonal grade,
contradicting its nonzero class since $\xi>0$.
Thus in the indicated units the maps are

| Source | Position | Target | Position | Coefficient |
|---|---|---|---|---|
| $Y$ | $(10,5)$ | $X$ | $(6,2)$ | $-\xi$ |
| $U$ | $(14,5)$ | $C$ | $(10,2)$ | $-\xi$ |
| $W$ | $(16,7)$ | $Z_{\rm sq}$ | $(12,4)$ | $-\xi$ |

All three ranks are one. A different nonzero
symbol on a source line scales the corresponding
row by its ratio to this source. These are
secondary source conventions. In particular
(4) does not specify an independently normalized
continuum instanton measure.


## 5. Exhaustion at the stated left weights

Use the all-order ray bound as in Physical,
Theorem 9, with the all-cut first limit and
finite list calculation verified in Two scales
§4. For $2n\le8$ it gives $r\le7$ and
$N=2n+r\le15$ on candidate cohomology. For
a source at $2n=9$ it gives $r\le8$ and the
only possible incoming grades to the two
weight-four lines are fourteen and sixteen.
Thus there is no omitted higher source at a
larger engineering dimension. On each finite
filtration the three rows remove all candidates
in the range except the two neutral-left-weight
lines. The unit is not a boundary by the physical
mean, and $S$ cannot be one since its square is
$\xi$ times the unit modulo a boundary. The
unit and $S$ have distinct exact order-four
characters. This excludes an additive extension
between these summands. The multiplicative
extension is fixed by the common-subtraction
identity itself. Passing to the union is exact
because any given vector and any proposed
primitive belong to finite cuts. We obtain
\[
              H(q)_{n\le4}=\mathbb C[1]\oplus\mathbb C[S],
                           \qquad [S]^2=\xi[1].                    \tag{5}
\]
This result concerns the specified left weight,
with no engineering-dimension truncation in
that range. It does not determine the diagonal
charge at every $N$ or the remaining high-weight
lowering maps.
