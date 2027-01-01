# Inverses on selected arguments of a Wick polynomial

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the middle level $j$ and
$[i,t]=[j-K,j+2K]$ of [Long window](long-window.md).
Write $R_{ab}=a_a/a_b=L^{b-a}$ for $a\le b$.
All orders are fixed before going into the plateau.
Use $\mathfrak p=g^{-o(1)}$ for an upper bound as there.
The lemma below gives two estimates for **flat transports**
that enter the inversion of the marked physical recurrence.
In both inversions the weight can be just that on a specified
subset of the arguments, which need not have invariant color.

## 1. Polynomial tests with a common terminal condition

Use the Wick coordinates of [Marked return §1](finite-step.md).
Keep every polynomial coefficient, including zero slots.
The one-child transport $\mathcal A_{ab}$ from $b$ to $a$
acts by the open linear map on every argument. Write
$\mathcal A_s=\mathcal A_{s,s+1}$. A change of axial root
at the linear level expresses the same curls on the new
tree and leaves the spin slots unchanged. Work first
on the cover. The finite-box errors, when using these
calculations on the physical arrays, are those of
[Short supplement §3](../overlap_adjoint_20261205/overlap_schedule_short_distance_review_supplement_dec26.md).
Only fixed powers of $g^{-1}$ are needed below.

Use unrestricted polynomial spin and linear curvature
tests, respecting the linear Bianchi identity, in the
analytic spin frame and link units of
[Short §§4–5](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md).
For one argument take the polynomial test at a vertex
$o$ in mesh units there. Its components, indexed by
degree with base $3/2$ or $2$ added, are linear jet
variables. Use divided derivatives or the dual convention
consistently in both the tests and Taylor series. An
equivalent description of the curvature tests is by
the radial one-form potentials modulo gradients.
Use no equation of motion. Write $P_{s,o}$ for
evaluation of the polynomial *inside* Wick ordering
on those tests. Extend by ordinary supermultiplication.
All identities concerning formal series are through
any fixed cut, for sufficiently late plateaux.

There are corrected linear tests $B_{s,o}=Q_s P_{s,o}$
on one slot extended in the same fashion. At $t$ use
$Q_t=1$. For an origin fixed in space across the two
levels,
\[
            B_{s,o}\mathcal A_s=D B_{s+1,o},
                \qquad D_{vv}=L^{-v}.                                \tag{1}
\]
At different origins use ordinary Taylor translation
of the test, at the indicated mesh. The matrices $Q_s$
are unit lower triangular in the weight and both norms
are bounded by $\mathfrak p$.

Indeed in the original coordinates the matrix on the
right of $P_{s,o}\mathcal A_s$ is $D H_s P_{s+1,o}$ with
$H_s$ unit lower triangular, by the principal alias
calculation of [Columns §2](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md)
and [Generation §4](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md).
The off-diagonal entries come from differentiating a
multiplier at zero. The same multiplier is used at
all origins after allowing for the ordinary Taylor
shift. To see this, a displacement of a slot in the
principal term multiplies its Fourier polynomial test
by the exponential of that displacement. Differentiation
of the exponential gives precisely the shift. All
other aliases vanish to the fixed orders, and the
gradient term vanishes on the curl. Thus the triangular
corrections in equal mesh units commute with the change
of origin. Solve
\[
               Q_s=D Q_{s+1}H_s^{-1}D^{-1}.
\]
In each strict entry the conjugation gains at least
$L^{-1}$. Equivalently group terms by a chain of strict
drops. Its length is bounded by the cut, and the sum
over the levels of a drop with positive gap is geometric.
This proves the asserted bounds without iterating
a fixed constant on a diagonal. The same argument works
with a center on a cell face, or with a fixed real
origin. Positions used to measure norms can always be
chosen within a bounded distance of the relevant root.

On the coarse interval $i\le s\le j$ fix the physical
origin at the fusion center and put
\[
             B_s^{[j]}=\operatorname{diag}(R_{sj}^{v})B_{s,o}.
\]
Then $B_s^{[j]}\mathcal A_s=B_{s+1}^{[j]}$. On the
fine interval replace $R_{sj}$ by $R_{js}^{-1}$.
This convention will make the action of an unselected
slot an exact translate in units of level $j$.
## 2. A bound on open transports

The following estimates use the exponential coefficient
norm (16) of Short, extended to degree zero and open
indices. Distances of slots use the root at that level.
Work with a sufficiently small fixed fraction of the
rate (19) there. For every fixed $d$, one linear
functional with zero moments of weights less than $d$
satisfies
\[
   \|\mathcal A_{ab}F\|_\kappa
            \le \mathfrak p R_{ab}^{-d}\|F\|_\kappa                \tag{2}
\]
for $d$ in its one-letter progression. No test at
weight $d$ has to vanish. Here and below the root
at $a$ can be the ancestor or can differ from it
by a bounded number of cells, with a fixed decrease
of the final exponent in the latter case.

For detail, the one-letter estimate in the paragraph
*The lines* of Generation §4 applies with no color
contraction. Normalize each image by $R_{sb}^d$.
Its moments below $d$ vanish exactly, and its $d$
reading is fixed. The estimate there bounds the
normalized single-argument norm by the initial norm
plus a fixed multiple of the compact $d$ stencil
norm. Here is also how to apply that estimate to a
noncompact input and keep an exponential norm.

* In the linear part of Columns §2 use the direction
  and slot norms there on a single argument. There
  is no exceptional support. The polynomial tests
  of all degrees below $d$ on the input vanish.
  In the Taylor expansion the gradient is zero
  exactly, and a remainder on the gauge row with
  $r+1$ differences costs $C_JL^{-2-r}$, on
  the spin row with $r$ differences it costs
  $C_JL^{-3/2-r}$. These are the bounds in
  *Expansion*, including the far argument estimate.
  To bound a residual of order $d+1$ use $r$
  giving this order. For an open color use the
  same linear argument prior to summing color
  indices. Neither the absence of invariant
  linear terms nor the bound for nonlinear
  variations of the gauge identity is needed.
  The higher polynomial moments of projected
  spin arguments are tested on the projected
  frame, as in that expansion.
* One can take the single-argument norm here
  on a sum of axial functionals with the cover
  of their paths, as in Short (17). For an
  infinite exponential input split off lengths
  exceeding the good box in that estimate.
  The path bound (20) of Short gives an error
  $e\|F_s\|_\kappa$ with $e=O(g^\infty)$ in one
  normalized step, including the finite-order
  readings, since the box grows with $b_s$.
  Apply the common-box recovery of the supplement
  to the rest. For a single curl this just means
  reading the coefficient on each off-tree link
  direction and for one spin slot reading the
  linear coefficient. The argument works with
  open color. If the expansion is done on
  covariantized functionals, transport the free
  color to the new root. Its first nonconstant
  term and all errors from changing a transport
  cost $\mathfrak p g$ in one normalized step
  on a unit exponential form, by the same
  bounds as in Long window (3).
* More explicitly, with $A$ the supremum of the
  normalized single-argument norms and $B$ the
  supremum of the normalized exponential norms,
  the compact reading split just described and
  interpolation in Long window (2) give, on any
  initial stretch, for unit input,
  \[
     A\le\mathfrak p+(C_J/L)A+\mathfrak p(g+e) B,\qquad
     B\le\mathfrak p+\mathfrak p\sqrt{(A+(g+e)B) B}.
  \]
  For the first inequality subtract the compact
  $d$ reading before applying the remainder
  estimate. Those stencils have vanishing lower
  readings and their normalized one-step costs
  are at most $\mathfrak p$. With the linear
  row the $g$ errors can simply be retained as
  upper bounds. For the second inequality use
  recovery of the unweighted coefficient sum
  at the preceding step. This pays only once for
  a factor $L^d$ in that inequality. The maxima
  are bounded by $\mathfrak p$, proving (2).

All pre-ratio constants here are those for a fixed
number of derivatives in the deterministic estimates
of Columns. In particular the constant in the
remainder multiplied by $L^{-1}$ is not the
exponential norm bound of a whole step.
## 3. Products and a variable profile

There is a many-letter consequence of (2). Let $P_s^w$
mean all moments through total weight $w$ on one root
using the corrected tests, and put $Z_s^w=\ker P_s^w$.
In a fixed parity take $w$ with the corresponding
integer or half-integer part. A missing low list
is allowed. Then
\[
  \mathcal A_{ab}Z_b^w\subset Z_a^w,\qquad
  \|\mathcal A_{ab}|_{Z_b^w}\|
                      \le\mathfrak p R_{ab}^{-w-1}.                \tag{3}
\]
This estimate includes sums of words whose moments
cancel only after summing.

To verify it, take one-letter compact right inverses
on every weight through the cut with all the other
readings through the cut zero, in the units at $b$.
Use any origin within a bounded mesh distance.
They exist for curl and projected spin by the
one-argument stencil construction of Columns and
the finite triangular change in §1. On a slot at
distance $z$ expand its functional in these stencils
and a remainder annihilating the tests through
the cut. The coefficients cost
$\mathfrak p (1+|z|)^C$. A stencil of weight $v$
has vanishing lower moments. On the remainder
use the first admissible weight above the cut
in (2), or the base weight if the list is empty.
In a product of these expansions, the terms of
total weight at most $w$ vanish in sum, since they
are the very readings of the input on polynomial
tests. One works in the symmetric and exterior
powers, symmetrizing the coefficient tensors with
the same signs before and after transport. The
higher terms obey (3) by (2), without taking a
power of a constant at every level. For the sum
over positions, the cost of the remainder on
the original slot is its exponential weight
plus the polynomial cost of the stencils. There
is no extra polynomial factor multiplying that
same slot's exponential. Axial conversion uses
the original tree on the input and the ancestor
tree on output. This proves the claim also for
exponential sums by absolute convergence. Compact
right inverses $E_s$ of $P_s^w$ with norm
$\mathfrak p$ follow by taking products. A scalar
uses the empty product.

For $s\ge j$ we also need the **sum over the children**
with a variable mark. Use a test on the closed cell
of the root in $s$ units, taking the dual of a fixed
$C^h$ norm, $h\ge\lfloor w\rfloor+1$ or larger as
needed. A fixed enlargement containing the descendant
boxes can be used. Take the supremum on the test
inside each coefficient sum. Mesh units and the
$\rho_s$ units of Columns (1) differ by $\mathfrak p$
at either endpoint. The moment list now includes
$z^\alpha/\alpha!$ of the profile argument about
the cell center, with $|\alpha|$ added to the weight.
Denote the summed transport by $\mathcal B_{ab}$.
It uses the same input law relative to each child,
including the child test translated and rescaled
from the parent. With this extended reading,
\[
 \begin{split}
    P_a^w\mathcal B_{ab}&=N_{ab}P_b^w,\qquad
    \|N_{ab}^{-1}\|\le\mathfrak p R_{ab}^{w-4},\\
    \|\mathcal B_{ab}|_{Z_b^w}\|&\le
                         \mathfrak p R_{ab}^{4-w-1}.                \tag{4}
 \end{split}
\]
For one specified descendant the profile substitution
is $z\mapsto c+z/R_{ab}$ with bounded $c$. The two
polynomial translations, on arguments and test, are
triangular, with diagonal equal to one before the
rescaling. Thus $N_{ab}$ is $R_{ab}^4$ times a
bounded unit lower triangular matrix times
$\operatorname{diag}(R_{ab}^{-v})$ on total weights
$v$. Its inverse has the indicated cost. The use
of (1) means there are no extra matrices to multiply.
The same proof applies without a profile and without
the factor $R_{ab}^4$ on a single path. The finite
right inverses for the profile use derivatives at
the cell center, or moments of smooth tests in the
cell. For the norm estimate expand the restricted
test in Taylor terms in $z$. A term of degree $l$
has factor $R_{ab}^{-l}$. The remainder after degree
$\lfloor w\rfloor$ has $C^h$ norm bounded by
$C R_{ab}^{-\lfloor w\rfloor-1}$ on a unit test.
This follows also on derivatives above that degree
by direct differentiation. In odd parity every
word has at least the base $3/2$. Use the
one-letter expansions above on each term. For
degrees with $w-l$ below the base use the
base bounds directly. Finally sum $R_{ab}^4$
choices. This proves (4), including the empty
word in even parity. The profile supremum is
never inferred from the value of the sum on
one smooth function.
## 4. Two boundary problems

Here are the estimates in the form used for the
selection of arguments. Take $b_*$ a common scale
for the forcing. It can depend on $j$.

**Fine interval.** Given $H_s$ of norm at most
$b_* R_{js}^{w-4}$ for $j\le s<t$, there is a
linear choice $Y$ such that
\[
   Y_s=\mathcal B_sY_{s+1}+H_s,\qquad
   P_j^wY_j=0,\qquad
   \|Y_s\|\le\mathfrak p b_* R_{js}^{w-4}.                         \tag{5}
\]
Choose the moment coordinates $c_s$ from
$c_j=0$ by $c_{s+1}=N_{s,s+1}^{-1}(c_s-P_s^w H_s)$.
By (4), each summand in $c_s$ has bound
$\mathfrak p b_* R_{js}^{w-4}$. The number of
summands is at most $2K=\mathfrak p$. Subtract
$E_s c_s$ and set the remainder at $t$ to zero.
The new forcing
$\mathcal B_sE_{s+1}c_{s+1}+H_s-E_sc_s$ has the
same bound and lies in $Z_s^w$. Its transport
to $r\le s$ gains $R_{rs}^{-1}$ on the indicated
scale, by (4). This proves (5). In particular
a number with its original test can be included
in the recurrence.

**Coarse interval.** Use one root, without the
profile, and output a row of weight $v$. Given
linear forms $H_{s+1}$ of norm at most
$b_* R_{s+1,j}^v$ on the inputs at $s+1$, there
are rows with
\[
   W_{s+1}=W_s\mathcal A_s+H_{s+1},\qquad
   W_j E_j=0,\qquad
   \|W_s\|\le\mathfrak p b_* R_{sj}^v.                             \tag{6}
\]
Here take $w=v$ in (3) and in the lifts $E_s$.
On $Z_i^v$ start with zero. The recursion on
$Z_s^v$ is closed and by (3) each summand
on $Z_s^v$ from an earlier $r\le s$ is bounded
by $\mathfrak p b_* R_{sj}^v R_{rs}^{-1}$.
To define $d_s=W_s E_s$ solve
\[
 d_s N_{s,s+1}
   =d_{s+1}-H_{s+1}E_{s+1}
     -W_s|_{Z_s^v}(\mathcal A_s E_{s+1}-E_s N_{s,s+1})
\]
backwards from $d_j=0$, now with $N$ on a single
path. The bracket is in the indicated kernel.
The inverse estimate $\|N_{rs}^{-1}\|\le
\mathfrak p R_{rs}^v$ proves (6). If the inputs
are empty use the same formula in weight zero.
If there are no low readings the calculation on
the kernels is already the solution.

Both constructions act on the indicated open
arguments alone. They respect any constant internal
symmetries of the transports by taking equivariant
compact inverses. They preserve fixed homogeneous
letter counts of the **flat** forms. Consequently
the size index of a new forcing and the arities
of its kernel do not change in these inversions.
No information about a spectator is used to choose
either boundary value.
## 5. The factors left unchanged

Fix a one-letter jet $a$ of weight $d$. There is
a smooth family $f_s(a,x)$ of open linear forms
in units of $j$ with these properties. The physical
point $x$ is given in $j$ units. Use the cell
containing it as root, writing $z$ for its
displacement in $s$ units. On the fine interval,
\[
 \begin{split}
   \mathcal A_s f_{s+1}(a,x)&=f_s(a,x),\\
   B_s^{[j]} f_s(a,x)&=e^{x\cdot\partial}a,\\
   \|\partial_z^\gamma f_s(a,x)\|_\kappa
                              &\le\mathfrak p R_{js}^d.              \tag{7}
 \end{split}
\]
The first identity includes the linear change
of axial root. In the second identity the origin
for $B$ is the origin of the $x$ coordinates. The
orders of derivatives and output weights in use
can be prescribed first.

At $t$ choose linear stencils for differentiation
at a real point in the unit cell, **exact on
polynomial tests** through an order exceeding $d$
plus all needed derivative orders. At a lattice
center use the compact moment inverse in §3 and
take the finite Taylor combination evaluating
the jet at the real point. Use centers around
that point with a smooth lattice partition of
unity of bounded support, multiplying by $R_{jt}^d$.
In particular the stencils agree on polynomial
tests also across faces. This construction is
translation equivariant for lattice shifts and
can be made signed equivariant by averaging. The
norms and any fixed numbers of derivatives in
terminal units cost $\mathfrak p$ before the
factor $R_{jt}^d$. On arbitrary jets below
$d+|\gamma|$ the differentiated stencil is zero,
since it is an exact derivative of a polynomial
of degree less than $|\gamma|$ after the $d$ jet
has been taken. Apply the linear open transport
from $t$ to $s$. Formula (1) proves the second
identity and (2) bounds the derivative by
\[
        \mathfrak p R_{jt}^d R_{st}^{|\gamma|}
                          R_{st}^{-d-|\gamma|}.
\]
This proves the last bound. In differentiating
one works on each receiving cell in one common
axial frame. The physical range of the
interpolation includes neighboring terminal sites.
One may transport them with the root of the
marked cell since at the linear level this changes
only the expression of the curls. A slightly
enlarged cell gives the required endpoint bounds
as well. Hence products of these factors can
multiply the test in (4)–(5), with the Leibniz
rule in the test norm and the product of their
indicated costs. This is why a uniform bound on
undifferentiated spectator stencils alone would
be insufficient.

In any finite collection of assertions use one
terminal order throughout. One may take these orders
increasing arbitrarily slowly on a diagonal
sequence, retaining $\mathfrak p$ bounds. For each
fixed list this just requires delaying the next
increase until the constants for that increase
are below the prescribed subpower budgets.
There is no inverse limit of matrices with a
hypothesized uniform norm in jet order here.
