# A common representation at almost every central reading

OpenAI Codex, 2027-01-01. D12. Use [center](center.md).
For the sector conditions compare
[the local operators in each sector §§4, 6](../../research/overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md)
and [Euclidean slabs](../../research/overlap_adjoint_20261205/overlap_diagonal_density_fibers_dec26.md).
We construct the representations directly on the continuous
central coordinates. In particular no evaluation of a chosen
measurable representative of an unbounded operator at a
specified null point is needed.

## 1. The pre-Hilbert spaces

For each $y\in X$ use the word space $\mathcal A$ of center
§3 with positive form
\[
          (A,B)_y=c_{A^* B}(y),\qquad
          \int (A,B)_y\,d\nu(y)=\langle A\Omega,B\Omega\rangle .     \tag{1}
\]
Indeed the compression of $A^*A$ is positive and the norm
closure is a commutative unital C*-algebra. Its characters
are positive. The null space is a left ideal by
$|(B A,B A)_y|=|(A,B^*B A)_y|$ and Cauchy–Schwarz.
Write $[A]_y$ in the completed quotient $\mathcal H_y$
and $\Omega_y=[1]_y$. Left action has the indicated form
adjoints. Any original identity on smooth vectors passes
as an identity of these actions. Also a bound
$\|B A\psi\|\le C\|R^k A\psi\|$ on smooth vectors gives
\[
            \|[B A]_y\|\le C\|[R^k A]_y\|                           \tag{2}
\]
for integer $k$ by the compressed positive difference.
Use (2) with extra powers on either side as well.

Translations act strongly continuously: the estimate by
$C |x|\|R A\psi\|$ for $U(x)-1$ implies continuity on a
dense set by (2). The infinitesimal generators there are
the original left actions of $H,\mathbf P$ by the second
order difference estimate with two graph powers. Write
$H_y,\mathbf P_y$ for the self-adjoint generators. Their
joint spectrum is forward. Indeed a translation integral
with Schwartz coefficients whose multiplier vanishes
on the forward cone is zero in the full space. Approximate
the integral by finite sums in norm from graph order one
to zero by the same estimate and integrable tail. Thus
it vanishes on the dense word span at every $y$, which
proves the spectral assertion by testing off the cone.
The heat factors and $R^{-1}$ act by their spectral
functions, by the same approximation using inverse
Fourier transforms of $e^{-s|E|}$ and its Laplace averages
with $e^{-s}ds$ (integrable densities, cut off tails
first). Since the word span is heat invariant it is
a core of every $H_y^k$. The actions with (2) therefore
extend uniquely to smooth vectors in all graph norms,
including the fields of energy (5), their adjoints on
that domain, every bounded slab and products of any
fixed length. Equalities on the common span extend by
those estimates. A compact real-time test limit gives
the same Schwartz action by energy (5).

For each closed row use its left action on the word
span first. Fullcone (1)–(2), in the units specified
there, give the same norm identity with $H_y,\mathbf P_y$
by (1). The combination with the formal adjoint is
bounded by $2H_y$ as a quadratic form. Closure from
the smooth vectors, identification of the adjoint by
positive heat and the essential self-adjointness of
Hermitian combinations follow by the proof of fullcone
§2: the span is a heat core, both adjoint candidates
commute with heat on it, and positive heat takes any
vector into their common form domain. Thus these
arguments also give the algebra on $D(H_y)$, the
bounds on higher domains and annihilation of $\Omega_y$.
Use the common $\sqrt2$ conversion for physical charges.
All right sides of locality (3) remain on the declared
lists.

## 2. Which vectors suffice

The countable data of center §3 are total at every
point by (2) or the direct norm estimate on $c_{A^*A}$.
Take a countable span of compact real-time local words
total on the original vacuum by locality §1. They are
also total in $\mathcal H_y$ for almost all $y$. For
each of the countable full words $A$, approximate its
original vacuum vector by a sequence in that span with
summable squared errors. By (1) the fiber errors tend
to zero almost everywhere. Take a countable intersection.
The same argument applies to ordered Euclidean separated
slab vectors total in the original representation by
locality §1, including those in each of a countable
base of positive open boxes by center §2. The real-time
local span is a core for each energy power by translation
invariance and the spectral-measure argument of locality
§1. Real exponents follow by spectral truncation and
approximation at the next integer order. Ordered
Euclidean vectors in the full positive half are cores
by positive heat.

On this common set the Poincaré group acts on the dense
real-time local vectors by the transformations of locality
(2). Indeed for the transformed word $A'$ the equality
$c_{A'}=c_A$ holds as operators on $\mathcal K$, because
$U(g)$ fixes that entire space by jointspace §4.
Apply this also to $A^*B$. The group laws therefore
pass isometrically, with inverse actions and strong
continuity by (2) and smooth dependence of the finite
label matrices and profiles. Their translations agree
with §1. Energy graph domains are invariant by the cone
and the group law. Covariance and locality extend from
this core. The closed row transformations follow on the
same core from their action on local products, the Weyl
law of lorentz §3 and vacuum annihilation. More explicitly
commuting a charge through each field gives its transformed
one-field map because the current shell and gradient
transform together in covariant §4. These finite label
intertwiners continue by the complexified Lie algebra.
The form bound extends the relation to $D(H_y^{1/2})$.
A full turn gives parity. The internal discrete symmetries
preserve the original compressed algebra as a set, acting
on $X$ by pullback. They need not fix the point chosen
for a vacuum. In particular this construction does not
impose an unbroken chiral generator on one pure component.

## 3. The invariant line

For $A\in\mathcal A$ and a point $y$, form the mean
$T_L$ of translations of center §1 on $[A]_y$. The
coefficient $c_A(y)$ is its vacuum projection coefficient.
Using (1) on the mean by Riemann approximation gives
\[
 \int \|T_L[A]_y-c_A(y)\Omega_y\|^2 d\nu(y)
      =\|T_L A\Omega\|^2-\|EA\Omega\|^2 \longrightarrow0 .
\]
Here $EA\Omega=c_A\Omega$ on $\mathcal K$. The means
on each fiber converge in norm to its invariant
projection by the same sinc argument. Fatou and the
countable total family show that almost everywhere the
whole invariant projection has range $\mathbb C\Omega_y$.
These full-measure choices may be made Borel since all
initial tests are continuous, and norm limits, countable
infima and intersections suffice. In particular
$\ker H_y=\mathbb C\Omega_y$ by the cone.

## 4. Euclidean recovery

For a compact completed product $T$ translated into the
slab $(0,\tau)$ take $\omega_y(T)=c_{A_\tau(T)}(y)$,
using the translation on the right. The extension is
independent of both the shift and width. Indeed an
empty interval adds a heat factor adjacent to an invariant
vector, and two containing intervals have a common
enlargement. Spatial translations commute through the
compression. Composition and the adjoint of jointspace
(2) give
\[
 \omega_y((\vartheta T)W)=
   \langle [A_\tau(T)]_y,[A_\tau(W)]_y\rangle
\]
in a common width for positive supports. The completed
space is the whole $\mathcal H_y$ by §2. At strict gaps
the single-field insertion agrees with the real-time
field continued by heat. For example use a smooth
unit-integral real-time delta sequence of width $\eta$
at the origin, between heat margins $a,b>2u>0$.
Translation of the point form differs from identity
translation by at most $2\eta C u^{-N}/(e u)$ by (4)
of energy and $\|(e^{itH}-1)e^{-uH}\|\le |t|/(eu)$.
The bound transfers by (2), also with spatial smearing.
Riemann sums of these heat sandwiches give the slab
for a single field by the same argument and energy §3.
Thus this comparison uses bounded quantities even when
the unsmoothed field applied to the vacuum is not a
vector at a point.

For a simultaneous Euclidean rotation use $T^\circ$.
Equation (4) and §4 of jointspace give $E[uT]=E[T]$
after independent shifts to positive times. Since both
are continuous compression functions times the cyclic
vector on $\mathcal K$ and $\nu$ has full support,
$\omega_y(uT)=\omega_y(T)$ for every $y$. In original
coordinates this uses covariant (5). For a separated
list rotate small neighborhoods into strictly ordered
times to recover the analytic expressions at all
distinct points. The joint measured law follows by
motion (1)–(3). In particular no contact counterterm
or scalar mean is refitted on the component.

The Euclidean expectations are tempered with bounds
uniform in $y$ at fixed degree. Here are details for
products of $p$ translated boxes of side $b$. Join time
intervals separated by at most one. Each connected
component has span at most $p(b+1)$ and fits a separate
slab with margins $1/4$. Compose with intervening heat
and use the graded sign. In a single such slab of width
$s\in[1/2,p(b+1)+1]$ use jointspace §2 at large fixed
$\ell$ and $m=\lceil\ell/s\rceil$, so
$s-\ell/m\le s^2/\ell<1/8$. Choose $\ell$ also greater
than $p(b+2\delta+2a_0)$ for a fixed small $\delta$.
Every spatial box then misses all cell faces by at least
$\delta$ for some common grid offset: per axis at most
$p((b+2\delta)/a_0+2)$ choices are excluded among
$\ell/a_0$. Repeated time cells have at most $p$
occupied spatial cells with at most $mp$ labels each.
Factor between cells by the gap and apply the individual
bounds of jointspace §2 with these fixed sizes, taking
the maximum over the finitely many $m$. Use small
endpoint boxes as in center §2. This gives an operator
bound independent of the translates, preserved by (2).
Expanding joint tests with Fourier series at order
$(r+4)p+2$ for the resulting separate order $r$, then
summing over unit boxes with weight $(1+|x|)^{4p+2}$,
proves the assertion and continuity on $X$ by uniform
approximation.
