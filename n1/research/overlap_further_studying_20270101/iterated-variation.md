# Iterating the two microscopic equations through the source subtraction

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending.

The distinction at the end of
[Startup §1](../overlap_adjoint_20261205/overlap_breaking_multiple_start_dec28.md)
matters. In a product of equation insertions no force differentiates
another force. In a composition of the corresponding variations it
does. We give the transformation between the two calculations on
the microscopic theory. This includes the operation on a product
of spectator fields of arbitrary weights. The transformation works
with all the fields at the **original cutoff**. No inverse Dirac
matrix or logarithm of a functional with nonzero index is needed.

## 1. Integrated differential operators

Use the centered operator order of
[Deletions (1),(4)](../overlap_adjoint_20261205/overlap_composite_contacts_dec25.md)
in the massless SU(2) adjoint theory, AP spin in all directions,
trivial center background, periodic gauge links. The expectation
$L_k$ is restricted to signed index $4k$ with the common original
division. Allow also the sum $L$. The only tests in this calculation
are smooth polynomial fields, including smooth link stencils, and
the force factors described below. In particular we do not apply
link differentiation to Borel measurements.

Each current position $i$ carries its spin, chirality and smooth
signed profile. For the plus output let
\[
 R_i= Z_N(q_N\mathcal E_{2,i}-\mathcal E_{1,i}),\qquad
 d_i= Z_N(q_N\delta_{2,i}-\delta_{1,i}).
\]
Use [Contacts (1),(5)](../overlap_adjoint_20261205/overlap_equation_contacts_dec27.md)
and both charge parts, in the units before the last constant
conversion of the current. The opposite output uses the reflected
coefficients. All fits are frozen. The first deletion is exactly
$2\gamma(F)\cdot P_+(1-D)C^{-1}\partial/(h_N t_N)$ summed with
the profile. For the second, in the spin, link and color contraction
of the gauge row, use
\[
 -\frac{g^2}2\left(
 X_b\mathcal X-X_b(\dot D X)_l\partial_l
      -B_{bl}\partial_l+\frac12 X_b B_{lm}\partial_l\partial_m\right),
 \qquad B=\dot D C^{-1},\quad \dot D=\mathcal X D.                 \tag{1}
\]
Here $b$ is the single row slot, $\partial_l$ are left deletions,
and $\mathcal X$ acts at fixed $X$. Include the profile, Clifford
matrix, sum and $1/(h_Nt_N)$ of the actual row. Use the same
operator convention in all terms of the exponent below. Conversion
to the specified physical order is made once on the entire ordered
coefficient, including the phases on the stencils. In particular
one must not insert an uncentered supersymmetry derivation into (1).

Each $d_i$ kills the unit, is odd and of differential order at
most two. For every test $F$ in the domain, exactly
\[
                 L_k(d_i F)= L_k(R_i F).                           \tag{2}
\]
Indeed the gluino deletion is at fixed links. The other deletion
uses Haar integration by parts. The sector indicator has zero
derivative throughout a neighborhood of the support because the
Wilson sign is gapped there. This statement holds also at a jump
in the kernel dimension of the massless half-overlap.

**Domain under iteration.** Allow products of positive-order
link derivatives of $\log w$ of the plaquette convolution on
its open positive set, multiplying smooth coefficients there
that extend smoothly to the support. Each derivative of a logarithm
is a finite sum of products of $j$ derivatives of $w$ divided
by $w^j$. Multiplication by the single original $w$ at this
face gives terms with the power $w^{1-j}$ even when many
different variations visit this face. By Startup (1), also
after any fixed number of further derivatives, each such
expression is bounded by $C w^{1/2}$ by taking the loss in
that estimate less than $1/(2j)$ for the final $j>0$.
Apply this at every affected face. The full weighted products
extend smoothly by zero, as in Startup §2. This argument applies
to derivatives of the tests themselves in the integration
by parts. Derivatives of $D$ of any fixed order are smooth
near the support by the spectral contour and the uniform gap.
Thus (2) remains valid after any finite number of operations
used below. A denominator in an intermediate logarithmic
derivative is never evaluated outside the positive set.

## 2. One exponent for every order of variation

Introduce an odd exterior variable $u_i$ for each equation
position, independent of all physical sources $y$. Extend
$d_i$ by graded linearity over the sources, so it anticommutes
with left differentiation $\partial_i^u$ in every $u_i$.
Take an even nilpotent exponent $P(u,y)$, with equation
singletons $u_i R_i$, physical singletons as prescribed, and
all multiple entries including **numbers**. Separate variables
are used for repeated copies of a test. We will specify the
multiple entries in §4. Write $M$ for multiplication. Define
\[
 \begin{split}
 \mathcal D_i
    &= e^{-P}(\partial_i^u+d_i-M_{R_i})e^P,\\
 \Gamma_i(A,F)&=d_i(AF)-(d_i A)F-A\,d_i F\qquad(A\text{ even}).
 \end{split}                                                        \tag{3}
\]
Then, acting on an arbitrary test,
\[
 \boxed{\displaystyle
 \mathcal D_i F=\partial_i^uF+d_i F+\Gamma_i(P,F)
     +\left(\partial_i^u P-R_i+d_i P+
                  \tfrac12\Gamma_i(P,P)\right)F .}                 \tag{4}
\]
For instance in (1) the bracket from the last term inside
the parentheses is $X_b B_{lm}(\partial_l P)(\partial_m F)$.
The two terms agree after interchanging $l,m$ and using
skewness of $B$. This term connects **different** factors.
The other terms have zero bracket. Expansion of the exponential
now proves (4), since a second-order operator cannot hit
three distinct factors. The combination $\partial_i^u P-R_i$
has no source-free term. In particular evaluating (4) does
not require multiplying by a free force insertion at each step.

For any ordered list, with unvaried sources left arbitrary,
\[
 \boxed{\displaystyle
 L_k\!\left(e^P \mathcal D_{i_s}\cdots\mathcal D_{i_1}F\right)
   =\partial_{i_s}^u\cdots\partial_{i_1}^u L_k(e^P F) .}            \tag{5}
\]
Use (2) on $e^P F$ and then on each successive output. Thus
no assumption about exact supersymmetry of the regulator
is involved. The coefficient in the source order on the right
uses the Koszul sign for bringing the sources to the left.
With $F=1$ set all $u$ to zero **after** applying the operators,
and take the desired spectator coefficient in $y$. This gives
a direct iteration on the completed physical spectator word.
All operations can be done in finite exterior degree.

Here are three checks of the content of the formula.

* With no spectators put $P=u_i R_i+u_j R_j+u_i u_j C_{ij}$.
  At $u=0$, $\mathcal D_j\mathcal D_i1=C_{ij}-d_i R_j$.
  Its integral is $L_k(C_{ij}-R_iR_j)$. The sign is that of
  moving the second source through the first row. The derivative
  of the force in $d_iR_j$ is required even at equal support.
* More generally put $P=P_0+u_i A_i+u_j A_j+u_i u_j C_{ij}$
  on the two-source slice, with all spectators retained. Write
  $D_i^0=e^{-P_0}d_i e^{P_0}-M_{R_i}$ and $H_i=A_i+D_i^0 1$.
  Directly from (3),
  \[
   (\mathcal D_j\mathcal D_i1)|_0
       =C_{ij}-A_iA_j-D_i^0 A_j + D_j^0 H_i .                     \tag{6}
  \]
  To see this use $e^{-P_0}e^P=1+u_i A_i+u_j A_j+
  u_i u_j(C_{ij}-A_iA_j)$. In particular the inner
  $A_j-R_j$ is differentiated. The last two terms together
  integrate to zero against $e^{P_0}$, although neither test
  is replaced by zero in any subsequent variation.
* The graded anticommutator is conjugate to
  $\{d_i-M_{R_i},d_j-M_{R_j}\}$. Its insertion anywhere
  in (5) gives zero by anticommutation of the two source
  derivatives. This is a consistency identity for **completed
  insertions** with the collar retained. It does not set the
  bare algebra of the vector fields equal to a translation.
  The physical translation in a mixed-chirality Ward identity
  is read from the coincident current contacts.

The transformations are stable under restriction to sublists.
Under a change $P\mapsto P+K$ with unchanged singletons
they are conjugated by $e^K$. The test and the outer weight
must be transformed together. Equation (5) is valid for each
$k$ before any combination. For resolving by integer chirality
use [Signed extraction](signed-charge.md) on the final
coefficient in the appropriate field order. Projection of
the inputs separately can omit the two-deletion term.

## 3. Locality after repeated differentiations of the force

At fixed physical side write $n$ for its microscopic length
in sites. The following bound allows us to localize (4)
**before** identifying any continuum contact. Let $V(X)$
be a coordinate word of a fixed number of centered slots,
with fixed-link matrix element $v$. Allow a sector
indicator and any multiplier of modulus at most one.
Let $I$ be the integral of $|v|$ including these absolute
multipliers and the gauge weight, in original vacuum units.
For a product of derivatives of log collars of total order
$h$ on any faces let $I_h$ use in addition its absolute value.
Uniformly in the coordinates, for $0\le\beta\le n$,
\[
       I_h\ \le\ C_h\{1+n^4\log(2+n)+\log^+(1/I)\}^{2h} I .        \tag{7}
\]
Interpret the right side at zero by continuity. The inequality
itself uses no flow estimate. At a selected fixed period the
site estimate in [Deletions, Lemma 1](../overlap_adjoint_20261205/overlap_composite_contacts_dec25.md)
then gives a polynomial bound in $n$, also for each sector.
The restriction to $\beta\le n$ is eventual on the logarithmic
trajectory. The powers here are deliberately coarse.

To prove (7), first extract $e^\beta$ from every plaquette
weight, in numerator and denominator. Each remaining face
factor is at most one. On the positive set
\[
 \frac{|X^a w|}{w}\le C_a(1+|\log w|)^{2a},\qquad a\ge1 .
\]
Here $X^a$ denotes any word of $a$ unit link derivatives.
In fact the constant for the bump in Startup (1) is at
most $C_a\epsilon^{-2a}$ by maximizing $t^{-2a}e^{-\epsilon/t}$.
The convolution bound retains that constant. Take
$\epsilon=1/(2+|\log w|)$. The logarithmic derivative
bound of order $a$ follows by the product rule with the
same power. With $T=\max_p(-\log w(U_p))$ the full
multiplier is bounded by $C_h(1+T)^{2h}$.

In extracted units the massless AP vacuum obeys
$Z_0\ge\exp[-C n^4\log(2+n)]$. Here are details to avoid
a relative assumption about a signed numerator. Restrict
every link to a ball of radius $c n^{-2}$ at the identity.
For the free symbol put $A(p)=\sum_\mu(1-\cos p_\mu)-1$.
The squared singular value of the free half-overlap is
\[
 \frac12\left(1+\frac{A(p)}
 {\sqrt{A(p)^2+\sum_\mu\sin^2 p_\mu}}\right).
\]
Its only zero on the momentum torus is at zero and it
is comparable to $|p|^2$ there. The spin signs exclude
the origin by distance at least $\pi/n$. The finite-range
Wilson operator changes by $O(c n^{-2})$ in norm by the
row and column bounds, and so does its sign by the fixed
gap and contour. Thus the smallest singular value of $D$
is at least $c'/n$ throughout these balls for small $c$.
The oriented Pfaffian is at least $(c'/n)^{6n^4}$ by
[Measure §2](../overlap_adjoint_20261205/measure_and_chiral.md).
Each extracted face factor has a fixed positive lower
bound and a link ball has Haar volume at least $c''n^{-6}$.
Use positivity for the rest of the integral.

Since $|v|\le1$ by the unit creation and annihilation
operators, the contribution to $I$ of $T>t$ is at most
$\min(I,\exp(C n^4\log(2+n)-t))$. Only **one** face
factor is needed for this bound even at simultaneous
hits. Integrate this tail from zero with derivative
$2h(1+t)^{2h-1}$, splitting at $C n^4\log(2+n)+
\log^+(1/I)$, to obtain (7). No inverse Pfaffian has
been introduced near a zero mode.

**Consequences for the variations.** Take the original
stencils and the counterterms in §4. At fixed word and
period, the sum of the absolute integrals of the terms
in the expansion of (4)–(5) with a long overlap chain
of length at least $b$ is bounded by
\[
                         C n^C e^{-c b} .                          \tag{8}
\]
A term here keeps each chain block intact. To see this,
use the fixed-length blocks of Startup §3 for every $D$
and its derivatives. Each further link derivative hits a
factor, with at most polynomially many choices in the
chain length at fixed order. An affected block has uniformly
bounded range and derivatives. Between affected blocks
the same exponential row and column sums apply. This
also follows directly by using blocks $(1-H^2/256)^K$
with $K$ fixed large, since their norm decays exponentially
in $K$ and their row sizes grow only polynomially.
For differentiations of paths in the other stencils one
keeps their fixed finite supports. The local fields and
scalar subtractions at the starting level cost fixed
powers of $n$ by Products (6),(8) and Multiple products
(2)–(5) below. Indeed there are only polynomially many
roots, the extracted powers on converting any fixed jet
to physical coordinates are polynomial and the number
of levels is logarithmic at most. The extra differentiated
Wilson factors have this same property. The number of
rows, slots and link summations is fixed apart from the
site sums and chain expansions. Bound the latter by the
block sums just described, and apply (7) and the site
bound to each remaining coordinate word. This proves (8).

It follows that for evaluating any fixed coefficient we
can truncate all differentiated kernels at
$b=(1+\log n)^2$ blocks at cost $O_A(n^{-A})$ for every
fixed $A$. One first writes (4), including the cancellation
of the isolated $R_i$. This truncation is for estimating
the expression. It does not preserve (2) exactly.
In the resulting formula an incidence with a bare slot
or link joins two positions at distance at most
$C_I(1+\log n)^2/n$ in physical units. This follows by
following the derivative to the affected block or
stencil and then following the two short supports.
A two-deletion joins all three positions within this
bound. An exponent counterterm already joins its inputs
on the diagonal with the indicated finite shifts.
Induction on the fixed number of operations gives the
same bound, with a changed constant, on the diameter of
each connected incidence. In particular outside these
diagonals ordinary graded differentiation of separate
factors suffices. For example if one equation position
is separated from **all** the other supports, the
completed integral is rapidly small at fixed side.
Place this equation first in the integration by parts
by (5), so that $d_i$ acts on the full remaining
coefficient. All its hits are long, and the incident
counterterms of this position vanish. This argument
does not discard contacts among the remaining positions.

## 4. The integrated continuum statement

Here use the actual increasing schedule, with the field
and unmarked inputs of
[Rows (1)–(4)](../overlap_adjoint_20261205/overlap_breaking_multiple_rows_dec28.md),
[Multiple products §§1–5](../overlap_adjoint_20261205/overlap_breaking_multiple_products_dec28.md)
and [Products](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md),
including their analytic hypotheses. We use **only the
first line** of Rows (3) for each $R_i$. Thus neither
the inversion on a single curvature detector nor a
separate limiting rate for the two equations is needed.
Write $R_i=J_{i,N}+G_{i,N}$ with the positive central
derivative of the test on the current. The remainder
is minus the sum of the six bracketed differences there.
For each subset of sources build $P$ by multilinearity
using the pure physical entries and Multiple products
(2)–(3) on every sublist with at least one difference.
Use the subtracted scalars including the translation
correction. A current carries dimension $7/2$ with
one derivative on its own argument, a difference $9/2$.
Both cost $9/2$ before moving derivatives.

Then the full expectation on the left of (5) with
$F=1$, all $u$ set to zero after differentiation, and
any fixed physical spectator coefficient extracted,
has precisely the limit of the single completed product
of all the currents on their differentiated arguments
and all the spectators. The order of the fields is
obtained by undoing the source permutation. More
quantitatively, at fixed sufficiently large selected
period its difference from the completed product with
ordinary profile derivatives and the same **moving**
current coordinates is $O_d(M_{0,N}^{-\alpha})$
for each $0<\alpha<49/50$ under those inputs.
Here $M_{0,N}=a_0/a_N$. This does not estimate convergence
of the moving coordinates to their limits.

Indeed (5) at the original cutoff gives the product
of the rows with the stated prescription. By the
[estimate for mixed sublists](mixed-rate.md) every
term with a difference has the indicated bound.
On the remaining terms replace each central derivative
by the continuum profile derivative **on the completed
product** by Rows §3 with cost $O_d(a_N^2)$, including
all the local scalar changes. Use the fixed test bounds
and then take the cutoff and selected period limits in
that order. The result holds for joint smooth compact
tests by the Fourier argument in Multiple products §5.
Any constant physical conversion multiplies both $R_i$
and $d_i$, and enters every corresponding sublist.
A further physical change of prescription on products
can be transported by the same finite source
substitution, including its incident terms.

This is a result for the sum of the terms of the
iterated variation. It gives neither separate bounds
for the coincident terms after removing their partners
nor the charge matrix on physical cohomology. The exact
identity in each sector and the locality estimate do
not imply sectorwise convergence at collisions.
[Finite tests](test_np_iterated.py) compare the two
operator formulas and all orders of three insertions.
