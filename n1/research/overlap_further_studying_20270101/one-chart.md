# A separated physical product in one holomorphic chart

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We establish **test 1** of
[Slot transfer](slot-transfer.md) on the massless four-AP
trajectory using the coordinates of [Long window](long-window.md).
No physical dilatation symmetry or global rotation of the state
is required. The construction is linear in a kernel on a
separated compact set. It can be used to test finite order
on letters before angular averaging. The latter order bound
is a separate problem.

## 1. The error of conserving an integer in a moving measurement

Write $O(g^\infty)$ for $O(g^D)$ for every fixed $D$, with
$g=(\log M)^{-1/2}$ as in Long window. Work first in the
uncorrected columns of Long window §3. Use the integer
$c$ of open arguments in [Pure chiral mass §2](pure-chiral.md),
with sign such that $c=-r$ on the free representatives.
In any fixed list on smooth disjoint mesh shapes, centered
on the physical law, the reading is $O(g^\infty)$ unless
the integers sum to zero. This is local to the comparison
window.

Here are details for arbitrary weights. The argument in
Pure chiral mass §2 through its bound on the unmarked
$\eta_s$ applies independently of the weights of the
external sources. A change of open integer on the
return of a specified list requires a nonzero-integer
unmarked occurrence, or a seed on the actual read.
The cost of this change in a single step is
$O(g^\infty)$ times the product of the input majorants,
uniformly on any window with $\log M_{s,t}=O(\log(1/g))$
on one plateau. Indeed use one distinguished occurrence
in the positive majorant of [Physical step](physical-step.md),
leaving its small factor outside. A nonzero input integer
on an exterior transfer is measured after removing the
reference occupied space. A pure number can only result
at zero remaining integer except for the same exceptional
cost. This includes resetting to the scalar reading. The
tests of [Moving a support](moved-support.md) preserve
these estimates.

To bound the integer errors in a column at $s$ compare
with its construction starting a finite distance above
$s$ with the usual compact initial data. For prescribed
accuracy $g^D$ take the ratio to this auxiliary start
at least $g^{-100(D+1)}$, and at most this times $L$.
All such windows fit eventually on the interior sequence.
Use [Fixed period §2](fixed-period.md) for the difference
of starts, including the reading matrices. The initial
columns and the prescribed unit readings are integer
homogeneous by the centered regular letter convention.
The regular stencils used here consist of invariant link
coefficients, and particle or hole slots with the
assigned sign. One may choose right inverses within each
integer before the transfer. For example take the
linear stencils by type and correct the successive
curvature terms within that type. The profile maps
and the link derivatives are neutral.
More explicitly one can conjugate each slot and each
prescribed reading by its integer phase at an arbitrary
angle and compare the two finite constructions. On
a fixed list the coefficient projectors have norm
bounded by one in the absolute sum over exterior
arguments. The disagreement of the two one-step
rules is bounded by the exceptional cost above,
uniformly in the angle. For the normalized singleton
recurrence the Lipschitz bound on the actual column
ball is at most $L^{C_w}$, with $C_w$ fixed on the
cut. This follows by differencing the linear image
and its finite reading, then using
$B^{-1}-C^{-1}=B^{-1}(C-B)C^{-1}$ on the triangular
reading blocks of Fixed period §2. The pre-ratio
column bounds, the factors $L^v$ through the fixed
cut and the linear estimate (1) there suffice.
Conjugated inverses have the same bound. Equivalently
one can difference the inductive column prescription
one weight at a time, with only finitely many transitions
to a lower weight and the same-weight recursion on
the zero-reading complement. Thus over the indicated
length the total amplification is at most a fixed
power of $1/g$ depending on $D,w$. One first chooses
the length for the difference of starts and **then**
the exponent of the one-step exceptional estimate.
Fourier projection proves the claim for the columns
at any prescribed accuracy. The proof also applies to
the lifted coordinates used in the whole shorter
window, by increasing the distance to the auxiliary
start by that entire window and allowing for a
further fixed power in its inverse telescope.

The middle-level data in Long window (4)–(5) use
flat Wick stencils in which pairings consume opposite
types. Their regular covariantizations preserve the
integer, and the true reading and column projection
just treated preserve it up to $O(g^\infty)$. This
last fact matters for a coordinate with many lower
subtractions. The $O_*(g)$ comparison with a flat
field **alone** would not give integer accuracy.

Finally truncate the return of a whole separated list
above and below $j$ at ratios exceeding $g^{-B}$ for
a sufficiently large fixed $B$ depending on $D$.
Above it use the arbitrary-power joint estimate of
[Thin frame §2](thin-frame.md), below it the total
return exponent $29/10$. Canceled singleton emissions
are removed with the same subtraction. Inside this
interval every error with the wrong integer has a
first violating occurrence or an erroneous input.
The linear parts cost at most $L^C$ per step at the
fixed cut and there are at most the number of labels
minus one joins, each with a scale polynomial.
The sums over roots on the scaled supports cost at
most another fixed power of $1/g$. The terminal
filled-cell error is smaller than every such power
by Thin frame §2. This proves the separated assertion
for centered lists, including the signs of the
partitions. A product separated on the mesh with
a nonzero sum can still have a nonzero physical
reading at fixed positions. The order $M^{-6}$,
for example, lies inside this error.


## 2. Consequence for the reduced charge

Choose free sections, detecting rows and splittings
homogeneous in the integer. The free detecting rows
are available by projecting any finite separating
set to opposite total integers, since the free
pairings preserve the integer. The ordinary reading
matrix on these rows is invertible on its image,
with a left inverse respecting integers up to
$O(g^\infty)$ by §1 and bounded conditioning on
each matched block. Derivatives and projection
along the physical null space thus preserve the
integer to this accuracy.

For the compact corrections in [Filtered charge](filtered-charge.md)
observe that the scaled stress tensor through four
of character zero only uses integer zero, and the
supercurrent through $7/2$ of character $\pm1$ only
uses that integer. Indeed three spinors already
cost $9/2$. Here one can first take the uncorrected
coordinates by type. The order-four action on
these coordinates respects the type modulo four:
the step and the compact projections commute with
that phase exactly by Filtered charge §1, and the
flat regular data of Long window §3, followed by
the full actual reading projection, use just that
same character. Alternatively this follows to
$O(g^\infty)$ from the integer test on the Gram
matrix. In the latter proof the triangular
order-four matrix has prescribed diagonal action.
If $G$ is the actual Gram matrix then
$\rho_0^*G\rho_0=G+O(g^\infty)$ by §1. Hence
$\rho_0^{-1}\rho$ in these coordinates is a
triangular unipotent isometry up to that error.
Use a triangular Gram orthonormalization in the
filtration order to conclude by taking the strict
triangle as in Filtered charge §2.

Apply the detecting rows to the angular shell with
its orbital subtraction and to the current shells.
The coefficients of the scaled tensors are bounded
by Long window §6. It follows that the six angular
generators have integer change zero up to
$O(g^\infty)$ and the phased charge has change
$-1$ to the same accuracy. Exponentiating on a
fixed compact set of generators, averaging and
inverting the near-identity correction preserve
this assertion. So does the free cancellation
of Filtered charge (4), choosing homogeneous
free pairs. Its homotopy has integer change $+1$
and its section and projection have change zero,
all up to $O(g^\infty)$. On the reduced space the
integer equals $-r$. Thus in the **full** moving
coordinates
\[
               T_j-T_{j,\rm gr}=O(g^\infty).                       \tag{1}
\]
This bound is on entries, including entries induced
by the lower admixtures in those coordinates. It is
not deduced from the singular values of the charge.

## 3. A chain identity at arbitrary output grade

Use $U_j=M^{-4}K_j$, and let $A,B$ be the full lifts
$U_j i_j a,U_j i_j b$ of homogeneous reduced inputs
of grades $N_1,N_2$ and ghost counts $r_1,r_2$.
Take a smooth compact density $\Phi(u,v)$ supported
in two disjoint fixed balls, or in a compact subset
of $u\ne v$ by a finite partition. Consider
\[
 \int f(z+v/M)\,\Phi(u,v)\,
            A(z+u/M)B(z+v/M)\,dz\,du\,dv .                         \tag{2}
\]
At output grade $N$ set $r=r_1+r_2$ and use the
weight cut $w=N+r/2$. Ignore a block if its reduced
output space is zero. For a positive output remove
the mean from (2) and use the centered output. At
$N=r=0$ take the scalar reading of (2) on a unit
center test. This is bounded and has the free limit
with error $O_*(g)$ by Long window §4.

For $w$ positive use the expansion and Taylor prescription
of [Descendant products §1](descendant-products.md)
through **this** $w$, irrespective of the sum of input
weights. Return its coefficient to $U_j$ coordinates,
project to $n=(N-r)/2$ and the corresponding character,
apply the free cancellation projection $\pi_j$ and
take reduced grade $N$. Denote this operation by
$P_{N,\Phi}$. Here the expansion is about the second
point because $f$ is translated. We explain the
precision of this definition.

* In the Taylor term of degree $k$ on $f$ use Long
  window §5 through $w-k$. The factor $M^{-k}$
  changes its physical error to
  $O(M^{-w-1+1/40})$ against each fixed separating
  exterior, by Local flux (3). A cut below the first
  available positive weight $w_0$ can omit the whole
  centered output. Indeed the first-cut expansion and
  the coordinate bound give $O(M^{-w_0+o(1)})$
  there, and $w-k\le w_0-1$. Higher Taylor orders
  and the removal of the output bump are controlled
  by [Nested estimates (1),(3)](nested-estimates.md)
  or the Taylor remainder argument of Descendant
  products. For example on a fixed physical component
  of input sum $d$ the scaled lifts cost $M^{-d+o(1)}$,
  canceling the factor $M^d$ in the crude point
  bound. Thus one may choose the last Taylor order
  larger than $w+3$. The derivatives on $f$ are
  moved to the output with their distributional
  signs. In mesh coordinates each contributes a
  bounded normalized translation.
* These estimates apply to smooth densities in both
  arguments. On slightly larger separated boxes
  expand them in a Fourier series, multiplying each
  factor by a fixed cutoff. The estimates on product
  shapes use a fixed number of seminorms at each
  cut. Absolute summation against the rapidly
  decreasing coefficients proves the assertion.
  One can specify linear coefficients by using
  fixed separating tests on every output weight
  cut before returning to mesh coordinates. Indeed
  the measured right side of (2) determines them
  up to the stated physical error, since a fixed
  left inverse on these tests is bounded. Its
  application to any expansion difference costs
  $M^{w+o(1)}$ on returning to mesh units.
  Thus this prescription is linear and differs from
  the actual tuning by $O(M^{-9/10})$ in mesh units.
* The same calculation works on any lower input
  in the same bounded cuts. The moving matrices
  before the last projection are bounded and have
  free error $O_*(g)$. In particular, on free
  representatives the leading term is the integral
  of the product of the two Taylor series at
  $u-v,0$, in holomorphic coordinates, projected
  to $N$. There are no mutual contractions on those
  representatives. The Taylor derivatives from $f$
  give precisely the common shift by $-v$ by the
  binomial formula. The antiholomorphic derivatives
  vanish in the free reduction by the mixed charge
  bracket. This also covers constant inputs by the
  single-insertion Taylor formula.

Vary (2) by $q$, normalized as in Filtered charge (2).
Expand either raised input through $w+1/2$. The error
in the unvaried expansion gains $M^{-1/2}$ by moving
the charge to the fixed exterior. Both errors are
therefore $O(M^{-9/10})$ in the raised mesh coordinates.
The mean terms cancel by the vacuum identity. On the
output the charge lowers $n$ by $1/2$ and preserves
the upper bound on $\beta$ in this passage. So the
projection to the assigned spin weight and character
in the unvaried expression followed by variation gives
the same block as projection to the raised assignment
after variation. The free cancellation intertwines
exactly, including on the variations of the inputs.
Only the diagonal can contribute from below to the
assigned output grade, in the sense that no lower
grade can reach it. On the inputs, lower terms are
$O(g^\infty)$ by (1) and the other matrices are
bounded. Dividing by $s_j$ costs at most
$g^{-1-o(1)}$. Hence with $D$ as in Slot transfer,
\[
         D P_{N,\Phi}-P_{N,\Phi}D_\otimes=O(g^\infty).             \tag{3}
\]
In this identity the product on a varied input uses
the raised assignment, exactly as required by its
definition. When the unvaried reduced output space
is empty one still expands on the entire physical
cut before projecting. If the physical positive cut
itself is empty the first-cut bound above suffices.
At the unit output there is no incoming reduced
ghost degree below zero.

## 4. Aligning the spectator translations

Take $\Phi$ a product of two radial probability densities,
the first in an annulus and the second in a much smaller
ball as in Descendant products (3). Identify $y=u-v$
with its two complex holomorphic coordinates. For
$y\ne0$ put
\[
          G(y)=\frac{1}{|y|^2}
            \begin{pmatrix}\overline y_1&\overline y_2\\
                              -y_2&y_1\end{pmatrix}.
\]
Then $G(y)y=(1,0)^t$. This is a dotted $SU(2)$
matrix times the positive dilation $1/|y|$.
On the reduced jets let $\mathcal R(G)$ act by
the dotted rotation and by $|y|^{-N}$ on grade
$N$, using the rotation convention in which
$t_y$ conjugates to $t_{G y}$. Here $t_y$ denotes
Taylor translation on each letter. This convention
is possible since the translation generators transform
as a doublet and raise $N$ by one. These matrices
commute with $D$ **exactly** by its grade and dotted
spin. They act by algebra automorphisms of the free
polynomial algebra.

In (2) apply $\mathcal R(G(y))^{-1}$ to both reduced
inputs before taking their lifts and $\mathcal R(G(y))$
to the reduced output. Precisely, contract the components
of $P_{N,\Phi}$ with the three matrix entries inserted
as additional factors of the test density. This requires
only smooth fixed densities supported away from $y=0$,
and all three transformations commute with the
corresponding charge in (3). Call the result $P_N$.
Then $P=(P_N)_N$ satisfies
\[
       P=P^0+O_*(g),\qquad DP-PD_\otimes=O(g^\infty)
\]
with **one** position $(1,0)$ in $P^0$. This argument
rotates the algebraic indices inside a smooth test.
It does not change the physical separation or act on
the vacuum. In particular it gives a simple rule for
using the second test of Slot transfer. A kernel on
selected letters with unselected factors translated
at $y,0$, even if the kernel is a distribution of finite
order on the separated support, becomes a kernel on
the same selections at $(1,0),0$. The spectator factors
are now independent of $u,v$ and come outside the
distribution. For a derivative distribution the identity
of the smooth spectator factors is used before taking
the derivative. The matrices multiplying the active
slots and selected outputs remain inside.


## 5. What this measures on actual cycles

In the scalar $(6,2)$ input twice and scalar $(12,4)$
output the rotations are trivial and the dilation
powers cancel. Thus the required component of $P$
is precisely the original radial measurement. The
lift of a diagonal cycle in this input is already
a full cycle: the first possible lowering would
land at $(2,-1)$ by Filtered charge (5). Now
[Descendant products (4)](descendant-products.md)
applies on these bounded full lifts with form
degree zero. In mesh coordinates the difference
from the physical product is a boundary at the
top plus $O(M^{-1+7/100})$, since $U_j$ and its
inverse obey both weight estimates. This gives
the second assertion of test 1. The proof does
not identify a coefficient by evaluating a
cohomology representative of $X$ in the final
physical quotient, where it is already zero.

The remaining test is the bound on selection
orders and on terms losing two or more even
letters. Control of the entire separated
measurement by $O_*(g)$ is insufficient for
that test.
