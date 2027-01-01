# Polynomial approximation of the actual returns to any fixed precision

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Continue the massless return on the
selected four-AP trajectory of [Marked return](finite-step.md).
For comparison with the supplied all-order charge we need
finite order in the number of arguments at each **fixed**
precision. Here we prove the estimate on one return with
all its inherited interactions. The approximation is made
inside a window on a single history. We neither vary the bare
coupling to take derivatives of the continuum limit nor
exchange an infinite power series with that limit.

## 1. Estimate

Use $g=(\log M)^{-1/2}$, $\ell=1+\log\log x_j$ and
$\mathfrak p=g^{-o(1)}$ as in [Long window](long-window.md).
Take any interval about $j$ with logarithmic mesh ratio
$O(\log(1/g))$, allowing a constant depending on a fixed
integer $d\ge2$. Enlarge the interval by another such
length at the fine end when estimating an inherited
coefficient. The bounds are uniform in all sufficiently
late cutoffs and periods on the selected history.
Use the actual parameters, including the two gauge
reset coefficients, wave, stationary actions and
bands. On each step in the original interval:

1. In the regular incoming exponent $E$, apart from
   the separately propagated numbers, one may use
   an ordinary covariantized polynomial $P$ with
   $\|P\|_\kappa\le\mathfrak p g^2$ instead of $E$,
   with anchored error $\mathfrak p g^{d+1}$, at
   the occurrences in a return. The degree is
   bounded by a finite $p_d$, independent of $j$
   and of every marked word. At $d=2$ one may
   use $p_2=4$. The comparison uses the two
   copies of constants in Marked return §2.
2. The normalized moment on fixed-degree Wick
   forms through this precision has an expansion
   \[
               \mathcal A_s+\sum_{a=1}^d U_{s,a}+
                           O_*(g^{d+1})                             \tag{1}
   \]
   in the actual marked norm with scalar included.
   $\mathcal A_s$ is the open transport in that
   convention. Each $U_{s,a}$ has exponential
   coefficient bounds $O_*(g^a)$ and acts by
   $\mathcal A_s$ on all unselected letters.
   There is a finite $m_a$ bounding the sum of
   the numbers of selected input and output letters,
   **independently of the input polynomial**.
   One can use $m_1=3,m_2=6$. For higher orders
   no optimality is needed. At the same precision
   the multilinear connected estimates on fixed
   lists use the original support assignments as
   in [Matched powers §3](matched-powers.md).

We only assert a comparison for each fixed $d$.
In particular coefficients at a given size can
depend on the actual running data at all levels.
There is no assertion of a power series with
constant coefficients or of a limiting radius
as $d$ increases.

Use the same exponential coefficient norms as
in Long window, allowing a fixed number depending
on $d$ of rate changes $\kappa\mapsto\kappa/(C_d\ell)$.
This is allowed in Short (19)–(20): the path
inequality becomes weaker, and a fixed number
of polynomial moments costs at most a fixed
power of $\ell$ besides the old costs. In
converting to actual covariantizations the
preceding domination of the cover cost also
remains available. Indeed a path of length $l$
costs at most $C(1+l/b_s)$ balls. The reduced
rates satisfy
\[
              \kappa b_s/\log x_s\longrightarrow\infty             \tag{2}
\]
by [Step (3)](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md),
since $b_s=\lceil\log^2 x_s\rceil$ and the
initial inverse rates at fixed orders are
bounded by powers of $\ell$. We always use
sufficiently late members of the given interior
sequence. The elementary bounds on powers and
rates follow also for a fixed product of the
constants there.

## 2. Uniform finite-order local replacements

We give the argument first on a single return
with polynomial inherited data. Write $s$ for
the receiving level. Cost estimates for these
comparisons need only fixed-ratio constants,
except when transporting a numerical remainder
with zero readings in §4. All Taylor degrees
and numbers of occurrences used below are
bounded in terms of $d$ and the indicated
inherited degree. Derivatives in the actual
norm have the direction weights of [Physical
step §1](physical-step.md).

**Length and tests.** Carry out the expansion
on the same real law and deciding reads as
Physical step §§2–3. Terms with a mandatory
seed have the bound there before summing over
the marked tree. It beats every fixed power
of $g$ even with any fixed additional rescaling
of one specified term by a power of $1/g$.
On a regular term the cost of a kernel tail
beyond a constant multiple of $b_s$ has the
same property by (2). When removing a hard
test for the regular calculation, use the
comparison of the actual marginal with the
full regular marginal in Marked return §3.
On bounded numbers of hits truncate their
total cover first at $(1+b_s)^2$, paying
a spare exponential for the rest. The union
bound on the truncated group has only
polynomially many sites in $1+b_s$, so the
assigned Gaussian tail gain
$\exp[-c_J S_s^2/(1+b_s)^C]$ suffices here
to any fixed accuracy. The constants allowed
in this application obey Step (3)–(4).
Moving an indicator in a product keeps its
opposite copy at a flag, as in [Moving a
support](moved-support.md). No large variable
or failed decision is Taylor expanded.

**Number of hits.** In the remaining terms count
each new residual or weak interaction once
and an old regular correction at least once.
Use exactly the rescaling of Physical step §4
with a fixed number of distinguished occurrences
and any fixed prescribed cover reserves. On the
rescaled disk for the weak labels the rooted
absolute estimate is bounded by scale polynomials.
If the marked input has fixed degree, any
polynomial in the number of hits arising from
slot choices can be paid by decreasing this
disk by a factor two. Undoing the rescaling
on more than $d$ weak factors then costs at
most $\mathfrak p g^{d+1}$, since its original
radius is bounded below by the reciprocal of
$\mathfrak p g$. This argument counts factors
in an exponential at a single Mayer label with
their original factorials. The unmarked exponent
uses connected terms, the marked moment its
normalized insertion as in Marked return.
The numerical exponents on the right sides of
the resets are held fixed. A choice of old
norm $\mathfrak p g^2$ in that rescaling costs
only another $\mathfrak p$ at a distinguished
hit. We do not need the polynomial inherited
data to satisfy the smallness conditions for
another unmarked induction.

**Taylor degrees.** For each remaining term
use the regular germs of [Rooted germs (1)](rooted-germs.md)
with the marginal and path estimates of Marked
return §§3–4. In a normalized link measurement
the negative power in the conversion is one
link unit, in a classical term it is two.
Take Taylor order at least $d+2$ before the
conversion in the latter, $d+1$ in the former,
and $d$ on ordinary analytic kernels. Expand
a chain of changes inside these expressions
to the same requested **net** order. The
difference between the common units and a
neighboring squared coupling in relative units
has cost $O_*(g^2)$, so its finite inverse and
square-root expansions have the ordinary
geometric remainder on this interval. Keep the
actual stationary row for the leading
transport. The classical residual starts after
the linear and quadratic cancellations already
used for the absolute estimate. Thus no
unmatched negative power remains in a product
of retained changes. A retained coefficient
in the unmarked reset of nominal order zero
or one may be combined with its compensating
term as in Marked return §2.

For precision, each unscaled small direction
costs $\mathfrak p g$, including one normalized
derivative on it. At a fixed Taylor order $p$
in these directions the remainder before
conversion is bounded by $\mathfrak p g^{p+1}$
times a polynomial of fixed degree in the
struck Gaussian coordinates. This follows
from the weighted analytic sum of Rooted
germs §1 on a smaller disk, the real segment
for the chart of [Remote response §§3–4](remote-response.md)
and the argument on the regular reads of
Physical step §3. For derivatives of the
remainder at orders higher than the truncation,
a differentiated Taylor monomial still carries
its full power because each derivative includes
one such direction. Equivalently bound the sum
of all multiplicities on the smaller disk by
$\sup_{m\ge0}(1+m)^R 2^{-m}$ at the current
derivative order $R$. This is bounded by
$(C(1+R))^R$ and is within $\mathfrak p$
by the growing-order estimates of Step (3)–(4).
The directions along the regular paths have
polynomial growth in their distances, paid by
the exponent as there. Gaussian density changes
can be differentiated on the positive segment
used in Marked return. Each derivative supplies
at most two extra Gaussian coordinates, traces
or entries of an inverse, with the indicated
link directions. Use [Window floor](window-floor.md)
on the actual marginal for the derivatives,
then its regular comparison. The weighted
Gaussian moment bounds with a fixed number of
additional strikes follow by the same score
estimate in Physical step §2. Thus integration
and the stated remainder estimate are valid
in the required differentiated norms. A Taylor
argument on a complex neighborhood of the hard
mask is never used.
**Locality and degree.** The finite polynomials
so obtained have exponential coefficient bounds.
Use the weighted hits of Rooted germs (1) on
each kernel of the Taylor term. After fixing the
trees, conditional Wick contractions joining
different kernels retain the regular line
exponent. On averaging, a joint cumulant of
the coefficients on different connected groups
is bounded by Rooted germs §6, (4), with the
changed site retained in the connecting tree.
More explicitly, expand moments at fixed tree
choice into contractions and group the connected
pieces of that graph. In the outer logarithm
sum the ordinary joint cumulants of the random
weights on these pieces. This is just the
partition identity for the logarithm of the
tree average of a formal exponential. An open
argument or one of the remaining root labels
fixes a hit. Use the path estimate for the
spanning trees in §6 there, then the fixed
powers for restoring the paths in §7. Empty
numerical terms for the unmarked exponent use
a fixed density root. Winding terms use the side
bounds of Physical step §3. This argument is
also available after adding an exponentially
localized polynomial old occurrence, by adding
its distance weight to the same paths. A
change of tree on such an occurrence can
only act through its argument substitutions
or their paths.

Every change of coordinates through degree $d$
is a finite polynomial substitution. In
particular inverting a normalized strip
substitution with identity linear part on the
independent axial variables is triangular in
degree: after terms up to degree $r-1$ have
been inverted the error at degree $r$ is
canceled by its negative, composed with the
linear inverse. For fixed $r$ the products
preserve exponential bounds by the same
finite tree argument. Insert the actual
stationary subtraction and its curvature
conversion before making the comparison on
ordinary axial variables. These are analytic
germs and finite plaquette and transport
identities on the common regular branch, with
the length bounds specified in Physical step
§4. At higher Taylor degrees no cancellation
of additional jets is required. In the
prescribed action, a factor of the changing
kinetic coefficient always has the curvature
square or its higher terms. Its normalized
expansion starts at cost $O_*(g^2)$ as in
Marked return. The copies of stencils and
the wave have the same bound. The coefficients
of all these stencils can be held at their
actual values in the approximation. The
subtractions of a value, an affine Hessian,
or a fixed spin moment on short supports are
linear extractions with their compensating
stencils. If applied to an error, use the
extraction and stencil together in the normalized
units of Physical step §5, so the factors
$t_s^{-2}$ cancel. Equivalently insert the
whole actual prepared reset and move the
opposite copies as in that section, keeping
their masks. We use the second convention.

In the unmarked result the degree of a retained
term in the output variables is bounded in terms
of $d$ and the old degree alone. To verify
finiteness directly, a retained term has at
most $d$ weak occurrences besides a prescribed
reset or action subtraction. An occurrence from
a primitive analytic row uses at most $d+2$
small directions and a bounded number of
explicit spin ends, a differentiated Gaussian
density at most $2d$ further directions.
An old polynomial of degree $p$ uses at most
$p$ substitutions of these finite degrees.
The number of inversions by degree in restoring
the output chart is bounded in terms of $d$
and these degrees. Pairing arguments only
decreases degree. Thus one has a finite bound
$f(d,p)$, with no dependence on the outgoing
level or the total earlier number of returns.
All bounds in this paragraph are also valid
for the kinetic and scalar subtractions on
a constant profile. This proves the fixed-step
replacement needed below.

## 3. The defect of the previous approximation

We now construct the approximants as a nested
family
\[
          P_s^{[d]}=P_s^{[2]}+
                    \sum_{a=3}^d R_s^{[a]},\qquad
          \|R_s^{[a]}\|_\kappa\le\mathfrak p g^a .                  \tag{3}
\]
The case $d=2$ is Marked return §2. Assume the
assertion at $d-1$ on a longer interval at the
fine end. Write $P_s=P_s^{[d-1]}$ and
$B_s=E_s-\mathcal C P_s$ in the actual arrays,
with $\|B_s\|\le\mathfrak p g^d$. The letter
$B_s$ here denotes an **array error**, not
a polynomial test. Use ordinary polynomials
modulo extracted values, with the scalar
and exceptional copies kept as there. The
following equation is useful:
\[
        B_s=\mathscr T_s B_{s+1}
                      +\mathcal C Z_s+\eta_s,\qquad
   \|\eta_s\|\le\mathfrak p g^{d+1},\quad
   \|Z_s\|_{\kappa'}\le\mathfrak p g^d .                            \tag{4}
\]
Here $\mathscr T_s$ is the actual one-mark
linear return with the $L^4$ anchors of the
unmarked density, and the wave and other reset
parameters fixed. The degree of $Z_s$ is bounded
by $\max(p_{d-1},f(d,p_{d-1}))$.

Indeed telescope the input in the original
connected regular expansion from the true old
$E_{s+1}$ to $\mathcal C P_{s+1}$. The first
derivative at the original data is the
linear marked step. The terms with at least
two differences have bound $\mathfrak p g^{2d}$
by rescaling the two distinguished occurrences
in Physical step §4. Throughout this operation
the short stencil copies are kept with their
original coefficients. Changes of placement
on regular germs retain their exceptional
copies as in §2. In particular a numerical
piece tested on a good support is passed
with the compensating term when changing
its mask. A single linear occurrence may
be centered after its number is extracted.
This proves that the remaining forcing in
(4) is the regular computation **on the
previous polynomial** minus $\mathcal C P_s$,
to the indicated error. Use §2 on that
computation and call its polynomial minus
$P_s$ the form $Z_s$. At this point its
coefficient norm at a rate $\kappa_0$ from
§2 is bounded by $\mathfrak p$ (a fixed
power of $g^{-1}$ would suffice).

The small coefficient estimate in (4) needs
some care. First $\|\mathcal C Z_s\|\le
\mathfrak p g^d$ in the actual norm by (4)
without its coefficient estimate, using the
known bound on both $B$ terms and the single-step
absolute bound. Recover on the common box as in
Long window (3). For an ordinary polynomial of
fixed degree this gives
\[
    \|Z_s\|_0\le\mathfrak p \|\mathcal C Z_s\|
                           +O(g^\infty)\|Z_s\|_{\kappa_0}.           \tag{5}
\]
To obtain (5) use the full triangular inverse
on the recovered derivatives through its
degree. The linear part on off-tree link and
spin indices is identity, with the stated
unit conversions, and the remaining slot
substitutions strictly increase polynomial
degree. The coefficients of the inverse on
the box cost at most polynomials of the box
radius and of the same unit conversions,
since only finitely many degrees occur.
The omitted lengths use (2), including the
tails of derivative readings. This is the
finite inversion option in Long window §2.
On the common good box the values removed
as constants are zero in these positive
coefficient readings. On passing to the
smaller rate $\kappa'=\kappa_0/\ell$,
Hölder on the coefficient sum gives
\[
    \|Z_s\|_{\kappa'}\le
          \|Z_s\|_0^{1-1/\ell}\|Z_s\|_{\kappa_0}^{1/\ell}
                    \le\mathfrak p g^d .
\]
The small loss $g^{-d/\ell}$ is subpower at
each fixed $d$. This is a **single** loss
in producing the prescribed forcing at
every level. It will not be iterated along
a path. This proves (4).

## 4. Recovering one more power without increasing degrees on a long path

Choose an auxiliary fine end $t'$ at mesh ratio
at least $g^{-10}$ from the finest level needed
and at most another factor $L$ beyond it.
Use (4) down from $t'$. Split
\[
         B_s=\mathcal C R_s^{[d]}+V_s,\qquad
                              \mathcal P_{\le4} V_s=0 .
\]
At $t'$ use the compact polynomial lift of
the readings through four from Marked return
§2. At a return to $s$ put in $R_s^{[d]}$
the **flat** conditional image of $R_{s+1}^{[d]}$
(including noise in ordinary coordinates),
the polynomial $Z_s$ and the compact polynomial
lift of the remaining readings through four.
Thus $V_s$ is the zero-reading part of
\[
 \mathscr T_s V_{s+1}
     +(\mathscr T_s\mathcal C-\mathcal C\mathcal E_s)
                      R_{s+1}^{[d]}+\eta_s ,
\]
where $\mathcal E_s$ is the flat ordinary
return. It never raises degree, so throughout
this recursion one may take
$p_d=\max(4,p_{d-1},f(d,p_{d-1}))$.
In particular an unbounded number of nonlinear
substitutions on degree $p_d$ has not been made.

For clarity the estimates for
$v_s=\|V_s\|,\ r_s=\|R_s^{[d]}\|_{\kappa'}$,
after decreasing the starting rate in §3
if needed, are
\[
 \begin{split}
 v_s &\le L^{-9/10} v_{s+1}
              +\mathfrak p(g^{d+1}+g r_{s+1}),\\
 \|R_s^{[d]}\|_0
     &\le\mathfrak p(g^d+v_s)+O(g^\infty)r_s,\\
 r_s &\le\mathfrak p(g^d+v_{s+1}+g r_{s+1})
      +\mathfrak p\sqrt{r_{s+1}\|R_{s+1}^{[d]}\|_0}.                \tag{6}
 \end{split}
\]
The first line uses exactly the pre-ratio
estimate for the zero readings in Marked
return (3), with $L^4$ anchors. In particular
it uses the actual one-mark step on $V_{s+1}$.
The known one-step comparison to the flat
return suffices on $R_{s+1}^{[d]}$. The
second line is (5) on the difference $B_s-V_s$.
The last uses (4), the cost of the compact
projection, and the exponent interpolation of
Long window (2) on the flat polynomial term.
Only the linear step on the zero readings
needs its pre-ratio constant here. For this
use take the cover reserves at the previous
orders and in §2 large enough for the fixed
number of subtractions. The conditional
approximation itself is always on one
prescribed occurrence and its connected
attachments, with the unmarked incoming
norms of Physical step. The spare output
reserves of that step give the same estimates
for prescribed marked exponents when treating
a remainder as a marked occurrence.

Taking maxima gives $v\le\mathfrak p(g^d+gr)$
and $r\le\mathfrak p(g^d+v)+o(1)r$ by the
square-root inequality, including the initial
costs at $t'$. Hence both maxima are at most
$\mathfrak p g^d$. The first line gives
\[
            v_s\le\mathfrak p\big(g^{d+1}
                            +g^d R_{s,t'}^{-9/10}\big).
\]
This is the desired error on the original
interval. Only a fixed number of length
enlargements and rate decreases are required
for each fixed precision. This proves (3)
and part 1 of §1.


## 5. A marked return

Use (3) at each old regular hit of a marked
return. A remainder hit costs $O_*(g^{d+1})$
by the rescaling with one distinguished
occurrence. All hits of $P^{[2]}$ have size
index two and a hit of $R^{[a]}$ has index
$a$. Keep the total cost through index $d$
in the finite replacement of §2. This grading
includes powers from the expansion of the
marginal, the chart changes, stationary
propagation, the wave and the two gauge reset
copies. At most $a$ changes occur at index $a$.
For one inherited polynomial use its bound
$p_a$, with only the subsequent finite
substitutions that fit within the remaining
index. Therefore in the Wick exponential
argument of Marked return §4 the number of
additional polynomial arguments and sources
at this index is bounded independently of
the number of marked letters. For example
each new substitution in a letter of the
source exponential uses one source, and
a derivative of order $r$ of a Gaussian
density creates at most $2r$ Gaussian legs.
Every contraction into the exponential
replaces an argument by one source. Converting
the output back to Wick coefficients obeys
the same count. The zeroth exponential is
unchanged, including across the tree average
by the linear tree independence proved there.
Extracting coefficients gives (1), with some
finite bounds $m_a$ as asserted. Choose them
nondecreasing and large enough that
$m_a+m_b\le m_{a+b}$ for the required indices.
The first two bounds are preserved because
the two original changes can be used at
these indices.

Finally polarize on fixed marks as in Matched
powers §3. The connected sums of §2 have the
same line estimates with a fixed number of
distinguished changes. Retain the original
support on each factor for the actual error,
using the ordinary moment and partition
identity to identify the polynomial coefficients.
The chart substitutions at common roots in
that identity can be taken through $d$ by
the finite inverse in §2. This finishes part 2.
