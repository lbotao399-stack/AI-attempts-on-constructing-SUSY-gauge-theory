# Matched curvature powers and the scalar of a physical column

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We prove a separated estimate on the
columns of [Selected lifts](selected-lifts.md). A change of
the numerical part of a marked array can be visible in every
product containing it. In particular, subtracting a number on
words up to length three, with no change on longer words, is
in general **not** an operator of order three on the polynomial
algebra. We will choose a physical representative including the
unit, using simultaneous translations of arbitrarily long
invariant probes. The diagnostic will use only finitely many
such translations and lengths for each fixed coefficient.

## 1. Result before decoding the output

Use unrestricted free jets as in [Open inverses](open-inverses.md),
and the **same** integer and column conventions as in Selected
lifts. For smooth densities on a bounded region of separated
positions $x_1,\ldots,x_m$ in units of $j$, there are physical
column representatives with the following rule, modulo $O_*(g^3)$.
The choice of the column of each word is independent of the
other words or positions. The rule applies to the whole
insertion after packing at $j$ and application of $W_j$,
before the final linear decoding of Selected lifts (6).

* At index zero take all pairings between different words
  with the continuum free contractions. Every remaining
  letter of word $i$ is translated by $e^{x_i\cdot\partial}$
  on unrestricted jets.
* At index $a=1,2$ select $k$ letters in all, with $l$
  output letters on this selection, $k+l\le3a$. Apply
  the zero-index rule to all unselected letters, with
  the original exterior signs. Sum over the selections.
  The kernels on the selections are independent of
  the unselected letters. They have size $O_*(g^a)$
  on fixed smooth tests, with a finite seminorm bound
  at each fixed list of grades. In particular a
  distribution on a position can multiply the
  smooth free pairings and translated factors on
  that same position. It must be evaluated **after**
  these multiplications.

The scalar of this rule is the physical separated
measurement. The higher rows, decoded as in Selected
lifts (6) and [Local flux (3)](flux-collapse.md),
give the centered physical coefficient through the
chosen cut. At leading order the free contractions
use the linear field equations. The untranslated
jet variables at the output need not satisfy them.
All choices can be made on the same exhaustion as
in Open inverses §5.
## 2. A calculation with the number temporarily left in

First use the full forms $S_s$ of Selected lifts,
including whatever number is prescribed by (2) there.
For a singleton allow addition of a pure numerical
**functional of the position test** to the physically
centered column. Denote the functional by $m_j(P)$ on
word $P$. For now take it to be the scalar of $W_j S_j$,
summing over the cells, with all forms referred to the
common root by the regular change of variables in §3.
Equivalently take the initial number at any intermediate
level in §3 and use all remaining emissions. By Selected
lifts (3)–(5) these choices agree on fixed smooth tests
to $O_*(g^3)$, with the same estimate for the true number.
In comparing to a centered column the difference in the
open part costs $O_*(g^3)$ on the interval of §3.
The functional on $1$ is just the integral and the
centered column on $1$ is zero. At this stage the
numbers on positive inputs need not be constant
multiples of the integral. Interpret products using
their multilinear expansion with these additions.

We detail the justification of the rule in §1 with
these temporary inputs, because returning a product
from one scale to another can create free contractions
at any intermediate level. A bound on individual
connected coefficients would not identify the
unchanged factors.

Put $\ell=1+\log\log x_j$ in the schedule notation
of [Short §1](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md).
Choose $b$ the first level above $j$ with
$R_{jb}\ge\exp(\ell^5)$. Thus $b-j=O(1+\ell^5)$,
$R_{jb}=\mathfrak p$ and $b<j+K$. On this
shorter interval even a product of the single-step
scale bounds over **all** the levels is $\mathfrak p$:
its logarithm is bounded by a fixed polynomial in
$\ell$. For this assertion use Short (1) for the
single-step polynomials, the bounded number of
arguments and the bounds on the prescribed ratios.
No such product is used above $b$.

At $b$ every nonsingleton connected array and joint
number so far emitted on the chosen separated supports
can be omitted to $O(g^\infty)$. Indeed a cover from
any such return connects points at a distance at least
$c R_{js}$ at the level $s\ge b$ of that return.
Use the estimate in Thin frame §2 before replacing
the spare exponential by a power. Its gain is at
least $\exp(-c'R_{js}^{19/20}/b_j)$ against fixed
powers of $R_{js}$ and the factors $P_j^C$.
The sum from $b$ up has the same bound with a
smaller $c'$, more than sufficient since
$\log b_j=O(\ell)$ and $\log(1/g)=O(e^\ell)$.
The support in this estimate concerns the test of
the **actual column**. There is no new microscopic
insertion at $t$. By Selected lifts (3) each actual
singleton at $b$ can be replaced in open norm by
the corresponding $S_b$, at cost $O_*(g^3)$ also
after summation of cells. The number accompanying
a physically centered singleton is minus its
remaining emissions as in Local flux §2. Thus with
the temporary additional functional it is precisely
the number of this full polynomial prescription,
up to $O_*(g^3)$ by the one-mark comparison. In
using the equivalence of the two levels one simply
transports the **full** polynomial from $b$ to $j$
by Selected lifts (2), retaining the scalars.
## 3. Returning a product across the short interval

Use the connected regular recursion and the disjoint
exceptional packing of [Physical step](physical-step.md)
on the original supports. We explain separately
the error estimate and an identity for the retained
polynomial coefficients.

**Error estimate.** At a step from $s+1$ to $s$
apply the expansion of [Marked return §§3–4](finite-step.md)
to each connected output, keeping its original
assignment. This use on distinct factors follows
by polarization: take one source variable per
factor, take the coefficient of their product,
and subtract products on proper partitions for
the connected coefficient. In the regular
calculation the lines connecting different
factors before Wick conversion are conditional
noise, the regular spin contraction, changes
of the read, or attachments through unmarked
terms. Each connected contribution has the
path bound of Physical step (2) and Short (20)
on those joining lines. Keep the conversion
to full Wick coordinates **inside** each
resulting connected polynomial for this estimate.
The full covariance then has polynomial cost
on that support, by Long window §2. It does
not have to join two distant supports with
exponential decay.

In more detail, give a factor its own label
until the connected coefficient has been
formed. Terms split into components by incidence
of conditional lines, interaction occurrences,
and changes on the specified reads, with all
slots on one factor incident to the same
label. The weights multiply across distinct
components, with the order sign, since the
normalized unmarked expansion deletes components
without a mark. Inclusion and exclusion on the
partitions leaves just the connected terms.
When using the marginal expansion one first
expands the covariance entries on all the
held coordinates. A cross covariance is a
line between its arguments and a differentiated
entry joins its change to that line. This is
the full regular marginal identity of Marked
return §3, after estimating the actual cutoff
differences there. It does not require
independence of the restricted Gaussian lists.
All Taylor errors and omitted interactions use
the one distinguished change of size $O_*(g^3)$
there or a total of at least three weak factors.
On the connected terms the same tree bounds
hold after distinguishing them, as in its §4.
A failure of a regular identification has the
exceptional estimate of [Moving a support](moved-support.md)
or the original exceptional gain. The same
argument uses the actual value of an old
exceptional input. This also controls numerical
outputs before their supports are erased.

For clarity on uniformity through this interval,
the absolute bounds in (20) for polynomial
terms allow the same exponential rate through
all the unchanged steps. Use polynomial losses
of distances inside the spare three quarters
of the input exponent, and the fixed number of
rate reductions at changes and joins. A path
of unchanged steps on a connected coefficient
uses just the single-mark flat return in Wick
coordinates. There are at most $m-1$ joins
and two changes in retained terms. For actual
remainders use the one-child bound with the
ordinary cover of the assigned terms and the
multilinear estimates of Physical step at joins.
Any product of one-step bounds needed here is
$\mathfrak p$ by §2. More explicitly, on an
input difference telescope one factor at a
time. On the same label set the propagation
of the difference is linear. In an inhomogeneous
term all factors come from strictly smaller sets.
Induction on the number of labels therefore uses
only a bounded number of such products and sums
over a bounded number of join levels. Numerical
terms already emitted are included by the
partition identity. Consequently the error in
total actual norm at $j$, with numbers, is
$O_*(g^3)$.

**Reexpression of the retained terms.** In this
calculation only, express the regular polynomials
at each level with one fixed root, an ancestor
path through the prescribed fusion center. The
following identity holds through the two indices.
Multiply the input polynomials in **ordinary**
coordinates, use their common-root expression,
and apply the single-mark normalized linear
return. This gives precisely the sum over
partitions of the connected outputs returned
in their own frames, after reexpression at the
new common root. Include the numerical terms
with the empty slot list.

Here is a proof. Work with finite argument sets
and Taylor polynomials first. On actual regular
arguments before replacing a kernel by a
polynomial, writing covariantized factors with
a common gauge choice is an ordinary substitution.
For a curvature an axial coordinate is a strip
sum at linear order. The change of tree on
normalized logarithms has this same linear
action modulo a gradient, followed by its
quadratic and cubic changes. A spin argument
uses the ordered change of transport. In
ordinary coordinates the truncated substitution
on a factor is inverse to the old chart followed
by the new one, with the direction chosen to
express the old factor on the new variables.
The truncated inverse is obtained by the two
subtractions in Marked return §3. Thus after
substitution the factors represent the same
germ through index two, including when evaluated
on the conditional arguments. The linear
curl relations on ordinary axial coordinates
are applied **before** nonlinear covariantization.
Equivalently use the independent off-tree link
coordinates, invert the regular strip realization
there to this order, and only then substitute
a second tree. This avoids imposing a linear
Bianchi relation on a nonlinear plaquette.
Open colors do not have to be gauge invariant
in this substitution. Each physical factor to
which the gauge change is applied is invariant
as a whole.

The normalized regular moment of the product
has the signed partition expansion of its
connected coefficients as a formal identity
in distinct nilpotent marks. Its constant
denominator is the common unmarked normalization.
A chart change after the conditional return
is again a substitution, so commutes with this
identity. Assignments to output roots sum to
one on each coefficient. The estimated omitted
terms have zero retained representative, or
can equivalently be kept with an $O_*(g^3)$
error in this identity. This proves the claim
for finite Taylor sums. For infinite sums use
the exponential bounds on kernels before
reexpression. All the additional paths from
changing origin have length at most
$C(1+R_{js}+\sum|\xi|)$ with the old slot distances
$|\xi|$, also allowing the previous connecting
paths on a connected support. Only a fixed power
of this length is needed per retained change:
a strip is a sum over a polynomial number of
edges and plaquettes, and a derivative of a
path product selects one edge. A change at
each of two orders costs the product of these
bounds. The moment bounds of the full covariance
add only polynomial factors. Thus the sums
converge absolutely, and these costs are all
$\mathfrak p$. One may first compare coefficients
on bounded lengths using a single box on the
cover, then pass to the limit in these sums.
For successive linear changes there is no need
for arbitrary moments of successively increasing
degree. Linear open maps compose before changing
a root on a curl. Between changes one uses
Short (20), with the deterministic displacement
$O(R_{js})$ in the bounds for the **polynomial**
distances. Alternatively the identity can be
applied afresh to the connected representatives
at each step, with only the one change of frame
on each end.

This reexpression does not enlarge an actual
marked cover by $R_{jb}$ cells. Such an enlargement
with its exponential price would not give the
claimed error bound. At $j$ itself the assignments
are within the bounded profile region with their
old tails. The exact packing of Local flux §2
applies there. For a changed mask retain both
terms in Moving a support (1), with their original
exclusions. The second costs $O(g^\infty)$ by
§2 there. The regular transport on the enlarged
good region is expanded through index two by
the same path substitutions, with remainder
$O_*(g^3)$ in actual norm by the spare cover.
Hence at this level one really has the
common-root polynomial with the error estimated
above. The identity on the shorter interval was
needed only to identify its coefficients.
## 4. The count and the unchanged contractions

In Wick coordinates the linear part of a root
change on a single word is the linear change
inside the ordering. Indeed the full covariance
on the linear curls and spin slots is the same
in both frames. Its first and second corrections
obey the counts three and six, by applying the
substitution just proved to a Wick exponential.
A corrected argument of degree $d$ uses one
input and $d$ outputs. In reducing back to Wick
ordering a contraction with an unchanged letter
exchanges one output for one new input. Thus
the same counts hold including all internal
contractions.

Now use the identity of §3 from $b$ downwards.
In multiplying the singleton Wick polynomials at
$b$, sum all full cross contractions at $b$.
Cross contractions involving at least one active
output either remove two active outputs or replace
one by an extra selected input. At every subsequent
step use the single-mark expansion on the common
Wick polynomial. At the end apply $W_j$. The
count of Selected lifts §2 gives $k+l\le3a$
throughout. All unchanged input letters therefore
either contribute an unchanged linear argument
or make a cross pairing at $b$. The output of an
unchanged linear argument is exactly its Taylor
series by (7) of Open inverses. An unchanged pair
uses the covariance at $b$ on its two $f_b$'s.

This last pairing equals the free continuum one
to $O_*(g^3)$, together with all fixed derivatives
needed on the tests. Indeed by the covariance
identity of Short Lemma 3 the difference from
the full line at $t$ is the sum of the conditional
lines above $b$. For positions on the separated
supports, (7) of Open inverses and the noise
kernel bounds of Short (20) give on a line at
$s\ge b$ a bound
\[
      \mathfrak p R_{js}^C \exp(-c\kappa R_{js}).
\]
The polynomial pays also for differentiation in
$j$ units. Use the exponential coefficient sums
on the two linear functionals, with half the rate
for summation. As $\kappa^{-1}$ is at most a fixed
power of $P_j$, the sum is $O(g^\infty)$. At $t$
use Short Lemma 3(d) with its supplement §5
and the differentiated compact interpolation
of Selected lifts §2. The error is bounded by
$\mathfrak p R_{jt}^{-1}$. This proves the
assertion including at cell faces, by expressing
the two linear functionals in the same frame
across a face before differentiating.

For each prescribed set of selected slots the
remaining possible free pairings exhaust those
on its complement exactly once. This can be seen
by retaining the matching at $b$ and assigning
an input to the selection at its first change,
including when paired with an active output.
The polynomial operations in §3 on a **single**
Wick insertion have no coefficients depending
on the set of labels of the other letters.
The roots in this computation are prescribed
independently of them. Consequently the remaining
pairings factor with the usual exterior signs,
also when an input word has no selected slots.
The estimates on changes in this calculation
are $\mathfrak p$ times the indicated powers
of $g$, by §3 and (5)–(7) of Open inverses.
The finite order test bounds first apply on
tensor products of smooth tests and then on
arbitrary separated supports by the Fourier
expansion with larger cutoffs of One chart §3.

We have thus proved the rule with the temporary
additions of §2. In particular $m_j(P)=O_*(g^3)$
for every word of length greater than six, since
no pairing is taken within a singleton and an
unchanged letter cannot give weight zero. We
next remove the dependence of this prescription
on the position test.
## 5. A translation test with long inputs

For every fixed invariant jet polynomial $P$,
\[
            m_j(P)(\phi)=c_j(P)\int\phi+O_*(g^3) .                 \tag{8}
\]
To see this, take two separated boxes with first
point $x$ and second point $y$. It suffices first
to test a monomial with fixed invariant color tensor.
Use an even linear curvature jet combination $A$
at $x$ and one $B$ at $y$, with color still open,
so that on the two boxes
\[
      \langle A_i(x)B_l(y)\rangle_0=\delta_{il},\qquad
      \langle p_i(x) B_l(y)\rangle_0=0                              \tag{9}
\]
for every one-letter component $p$ of $P$. The
brackets are free lines. The linear combinations
may depend smoothly on $y-x$ and are inserted as
coefficients of the joint smooth test.

For existence take $y-x$ near a fixed nonzero
time separation. On curvature jets in the free
quotient through any fixed order the reflected
one-letter pairing is invertible by the free
Gram argument of [Filtered charge §2](filtered-charge.md).
More explicitly each reflection form is an integral
of an amplitude norm with a strictly positive
exponential in the energy. A polynomial amplitude
vanishing almost everywhere vanishes on the
whole positive null cone, giving just the linear
equations already imposed, as in Physical brackets
§3. Reflection of the tensor indices is an invertible
change on this list. Invertibility persists in
a neighborhood by smoothness. Take $A$ of order
higher than all letters in $P$ and nonzero modulo
the equations. Take $B$ in the dual list using
this inverse, including the fixed change of
reflection indices. The spin lines with $B$
are automatically zero. One can cover arbitrary
compact first supports by finitely many such
pairs of boxes. Only a neighborhood of each
chosen separation is needed.

Put $H=A\cdot A$, $K=B\cdot B$. In the temporary
rule evaluate the two inputs
\[
                        P H^n,\qquad K^n .
\]
Divide their scalar by
\[
                  d_n=\prod_{q=1}^n 2q(2q+1),\qquad d_0=1,           \tag{10}
\]
the full cross pairing of $H^n$ and $K^n$ for
three colors. We claim the resulting distribution,
modulo $O_*(g^3)$ for each fixed $n$, is a
polynomial in $n$ of degree at most three, with
constant term $m_j(P)(x)$ times the integral in
the second variable.

Indeed the scalar requires every letter of $P$
to be selected, by (9), since there is no
second ordinary word. The remaining selection
uses equal numbers $r$ of $A$ and $B$ by the
unchanged pairing rule. Thus $2r\le6$.
For the coefficient tensor on these slots
let $D^{(n)}_{i_1\ldots i_{2n}}$ be the symmetric
tensor giving $(z\cdot z)^n$. Its squared norm
times $(2n)!$ equals $d_n$, by differentiating
$(z\cdot z)^n$ with the Laplacian $n$ times.
Choosing $r$ slots on each side and pairing all
others gives after division by (10) the tensor
\[
 \frac{(2n)_{\underline r}}{(r!)^2}
   \frac{\sum_I D^{(n)}_{i_1\ldots i_r I}
                      D^{(n)}_{l_1\ldots l_r I}}
        {\sum_J D^{(n)}_J D^{(n)}_J}.                              \tag{11}
\]
The multi-index $I$ has length $2n-r$. An
ordered-kernel convention changes only the two
constant factorials. For $r=0$ the result is
one. For $1\le r\le3$ the ratio can have
$n$ dependence. We give the cancellation because
assuming a constant partial trace of a symmetric
tensor could give an erroneous interpolation.
Use normalized surface measure on the real unit
two-sphere. The tensor $D^{(n)}$ equals
$(2n+1)\int u^{\otimes 2n}\,du$ by the elementary
moment of a coordinate on that sphere. Its squared
norm is $2n+1$ by one more such integral. Write both
tensors in (11) this way and differentiate
$\int (z\cdot v)^{2n}\,dv=(z\cdot z)^n/(2n+1)$.
The result including the prefactor of (11) is
\[
    \frac{1}{(r!)^2}
     \int u_{i_1}\cdots u_{i_r}
      \left.\partial_{l_1}\cdots\partial_{l_r}
                  (z\cdot z)^n\right|_{z=u}du .                     \tag{12}
\]
On the unit sphere each term has a falling factorial
in $n$ of degree between $\lceil r/2\rceil$ and $r$.
The formula gives zero also when $2n<r$.
This proves the polynomial claim and identifies
its constant coefficient. When (9) uses variable
coefficients all these identities are identities
of **smooth multipliers of distributions**.
For example the product of the coefficients of
unselected $B$'s with their free lines simplifies
to (9) before any distribution differentiates
the test. All scalar kernels left on the selection
are the ones for fixed selected letters of §4.

For $n=4,5,6,7$ both words have length greater
than six. Their temporary additions vanish to
the required precision, hence their correlations
are the true centered ones to $O_*(g^3)$. This
uses boundedness of the other fixed measurements
and the finite test seminorm bounds. They are
jointly translation invariant by the physical
translation prescription of [Fixed period §3](fixed-period.md).
The same is true for a simultaneous infinitesimal
translation, testing the original distributions
on $(\partial_x+\partial_y)\Phi$ in any direction.
The polarizations depend only on the difference.
By interpolation at zero, with coefficients
$35,-84,70,-20$ on these four values, the same
infinitesimal translation estimate holds on
$m_j(P)(x)\,d^4y$. Integrate a unit bump at $y$.
This proves that all first derivatives of $m_j(P)$
are $O_*(g^3)$ on each bounded first support.

Choose a fixed compact bump of integral one to
define $c_j(P)$. To see (8) subtract from any test
its integral times this bump. On a larger box a
zero-integral test is a sum of four derivatives
of compact tests with fixed seminorm bounds.
For example subtract a unit first-coordinate
bump times the first marginal and take the
antiderivative of the difference in that
coordinate. Repeat on the remaining marginal
in each successive coordinate. The last
marginal is zero. This proves (8) with seminorms,
including for tests extending across several
cells. The construction is linear and one may
use a signed-invariant bump. The integer
selection on the unit row is zero modulo
$O(g^\infty)$ for nonzero input integer by
the choices in Selected lifts §1. Take the
constant zero on those inputs.

## 6. Physical representatives

Use the centered field of §2 plus $c_j(P)1$
in the scaled field units, with the unit itself
unchanged. The change is filtered and $O_*(g)$
on positive words by the singleton bound of §4.
It agrees at different cuts since it is made
on the underlying column. Equation (8) proves
the rule of §1 on this actual family: replacing
the temporary numbers one at a time costs
$O_*(g^3)$ in the matched coefficients and in
the scalar, by the uniform seminorm bounds
and the finite partition formulas. A test on a
derivative of a column uses the distributional
sign. The addition to that derivative vanishes.

This argument chooses a unit extension at the
scale of comparison. It does not change the
physical state or assign a new value to a
separated vacuum coefficient. When reading
a top positive weight, one can remove the
mean from the physical output before decoding.
At weight zero the scalar rule itself must be
used. Subtracting every temporary singleton
mean on the **inputs** after proving the
order bound would in general lose that bound.
