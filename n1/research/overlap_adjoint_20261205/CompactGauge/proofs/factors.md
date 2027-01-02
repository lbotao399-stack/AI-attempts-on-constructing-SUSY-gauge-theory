# Separating the central and interacting jets at one position

## Calculation before Wick pairing

Use the enlarged coordinates of [the small-box argument](short.md)
with [the additional central readings](mixed_jets.md) at a
common fixed reference $r$. Use a separate smooth test $z$ for
each central argument of a Wick symbol, closed for a curvature.
Polarize, alternating on odd slots. Work first at $T=N$ and
in the reference on a lifted box, before any pairing of $z$.
A multi-index $\alpha$ below specifies the separate derivatives
on all the $z$ arguments. Write $Z_\alpha$ for the ordered product
of those derivatives with the prescribed tensor coefficient.
The pure tensors at this stage span the joint tests used below.

For a simple label of weight $w>0$ with reading $v$, take its
one-position column at $r$ on the modified profile
$$
               (\partial^\gamma f) Z_\alpha .
$$
Use the original simple singleton subtraction, including the
[translation average](translations.md), on this **whole** profile.
Take the displayed physical derivatives, with the conversions
$a_r^{-u}\rho_r^{-|\alpha|}$ for the central arguments of
undifferentiated weight $u$ in the mixed system. Require
$w+u+|\alpha|+|\gamma|\le\bar w$.

Modulo terms with no simple constituent this is exactly a
linear combination of the mixed columns at the same upper
weight. Here are details of the triangular comparison.

* At $N$ the simple lift is a finite sum of original stencils
  at a root with derivatives on its profile of order at most
  $w-w'$ on simple weight $w'$. The product rule gives at most
  $w-w'$ additional central and profile orders **in total**.
  These are the very same raw mixed stencils. Choose the product
  lifts of [the joint calculation](joint_columns.md), with the
  separate equivariant projections on the central arguments.
  The permissible changes of derivative coordinates on the closed
  jets commute with those projections.
* The subspace of coefficients with no simple constituent is
  invariant in the one-label transfer. On the quotient by this
  subspace, multiplying the old physical profile by the ordered
  $Z_\alpha$ commutes with transfer before changing the reading
  basis. In fact the one-label shell acts identically on the
  physical open fields. The extrapolated simple scalar that a
  mixed column retains is precisely in the omitted subspace.
  The [ordered inverse](columns.md) is invertible on that subspace
  and on the quotient by block triangularity. Thus it suffices to
  compare the readings at $r$.
* At that level evaluate on separate homogeneous closed
  polynomials and a divided profile monomial. A nonzero result
  needs at least $\alpha$ and $\gamma$ in their respective
  orders. The remaining degree is the profile degree of the
  simple reading by the product rule. Through total weight
  $w+u+|\alpha|+|\gamma|$ the only possible nonzero reading
  in the quotient is consequently the given simple top with the
  original central jets and external derivative. This uses
  **all** simple field and profile zeros. It gives exactly the
  tensor pairing of the chosen jets after undoing their dilations.
  For higher tests in the enlarged list use the common triangular
  matrix of [the columns](columns.md). Ordering by total weight
  proves invertibility with both norms bounded at fixed $r$,
  uniformly in the cutoff and side.

The same argument applies to a product involving several
interacting ideals by keeping those ideals together in $v$.
It uses no multiplication of two distributions evaluated at
the same spacetime argument.

## Recovering the remaining coefficients

The simple singleton subtraction with the translated convention
is a finite sum of derivatives of the input profile evaluated
at the original sites. Its coefficients are constant at those
sites by the microscopic average. The remaining pure central raw
coefficients from the triangular change are also constant there.
Thus the difference in the preceding comparison is, exactly,
$$
 a_N^4\sum_{\substack{o\\\mathrm{sites}}}
       \sum_{\substack{\gamma,\alpha\\
                         |\gamma|+|\alpha|\le\bar w-u}}
       c_{\gamma,\alpha,N}
           (\partial^\gamma f)(a_N o) Z_\alpha(a_N o).
                                                                    \tag{1}
$$
The upper order follows for the simple subtraction since its
terms act on the original starting functional, whose profile
orders are at most $w$ before the product rule. Polarized
tensor components in (1) are implicit. At fixed reference
and side the coefficients cost at most a fixed power of $H_N$,
by the raw inverse, the scalar sum and the number of sites
in [the collision bounds](collisions.md).

For smooth supported arguments change the sum into its integral
before passing to the limit. The error for a term without its
coefficient is $C_j a_N^j$ for every $j>4$ by the Fourier series
on the torus and the sum over the nonzero dual lattice multiples.
Use $j$ larger than the fixed power above. Integrate by parts on
$f$ and use the closed-jet relations. This yields a finite
independent list of pure central polynomial coordinates
$$
                \int f(x)\, Z_\alpha(x)\,d^4x .
$$
Use a basis after symmetrization and alternation. Every one
of these functionals is supplied by a pure central column.
In fact central Taylor derivatives of order $i$ annihilate
every smaller degree on the entire child list. At equal degree
they read the same value at every child. The only weight
factor is $L^{-u-i}(b_{s+1}/b_s)^{2i}$ and the profile
derivative factor of [the extra arguments](mixed_jets.md).
The inverse telescopes to the usual quadrature with physical
derivatives. For the special central inputs the same integral
is used directly. This proves the identification on pure
central coefficients, including the linear Bianchi relation.

To bound the coefficients **after** integration by parts,
evaluate the difference at $z$ in the unmarked simple
expectation on the reference. The simple product is bounded
by [the source estimate](source_limit.md) on its modified
profile. The mixed expression is bounded by the same proof
with its open arguments tested on $z$. This last assertion
uses a single tile, no central pairings, and fixed smooth
norms on each of the arguments as in [the tile bound](tiled_jets.md).
The one-point scalar adjustment is bounded by its translated
expectation formula. These bounds pass through the two
limits on any finite set of such tests. The independent
functionals above have an invertible evaluation matrix on
a finite set. Indeed prescribe arbitrary central spin jets
by polynomials and each closed curvature jet by the exterior
derivative of its radial primitive with a cutoff outside
the test box. Polarize and test with smooth bumps tending
to a point. The jet matrix has full rank, hence so does
one fixed sufficiently small choice of bumps. Use this
one choice throughout all sufficiently large sides.
This bounds the independent coefficients, including their
volume limits. Select their values with the other finite
matrices. The possibly large individual coefficients of
discrete total derivatives in (1) never enter as new physical
normalizations.

## Separated products in four-space

At distinct closed supports the starting exponent is the
product of the one-field polynomials with the graded signs.
In the smooth covariance comparison the Wick-ordered central
legs pair only between distinct positions. Every remaining
edge is a smooth tensor on the product of the two supports.
For sufficiently large $t$ it agrees there exactly with the
unsmoothed continuum tensor by [harmonic mean value](shells.md).
For the increasing-side limit the images give a smooth error
tending to zero, by scaling the regular part of the unit
torus Green function. To apply (1) to such an edge, expand
it on slightly larger disjoint boxes into smooth factors,
closed on curvature slots, using the radial primitive before
Fourier expansion as in [the tile proof](tiled_jets.md).
At any specified derivative orders the products of norms
are summable. At fixed side use that many extra orders in
the quadrature error, so even the discrete total derivative
terms in (1) disappear. The other simple insertions have
bounded joint seminorms on these disjoint supports. Alternatively
perform the full joint quadrature error on the smooth edge
functions first. Errors of the true lattice relative to the
smooth contraction are already zero in the cutoff limit by
[the joint estimate](source_limit.md), applied to the **original**
mixed labels before this separated change.

Consequently on separated products the change of coordinates
just proved gives the graded tensor product of

* the interacting simple **joint** hierarchy on the specified
  returns, including its singleton convention, and
* the ordinary Wick polynomials of central Maxwell fields and
  the free central gluino.

Use the common empty multiplier of [the small box](short.md)
once, with the whole word projected. A permutation of two equal
copies or a simultaneous diagram and central rotation acts on
all arguments at once. A test involving one copy can equivalently
be kept open in its parallel frame and the whole tensor averaged.
On four-space the zero-flux central Gaussian is the same on each
surviving return by [the surviving components](toral.md).
No factorization of the individual simple sheets on a permuted
torus is asserted. All coordinate changes are real with the
adjoint convention and equivariant, by uniqueness on each
triangular quotient and uniqueness modulo total derivatives
in (1).

In particular at scale $a_q$ use the simple comparison of
[the Wick calculation](wick.md) on the modified profiles,
and the exact homogeneity on the central legs, of weight
$u+|\alpha|$. A scaled smooth central cross kernel with
its two endpoint powers is independent of $q$. Its fixed
smooth tensor expansion makes the error at most $C\epsilon_q$
for each fixed separated list in these coordinates. In an
enlarged space with profile derivatives the pure central
block uses the exact integral representatives modulo
integration by parts, or their original redundant profile
basis. The difference (1) adds a pure central block to
the simple and central product coordinates. This triangular
map with identity pure block is invertible also after choosing
representatives of the integrated coefficients. It therefore
gives the same dimension comparison for mixed jets as for
simple jets. In the absence of simple ideals the comparison
is an equality with the free hierarchy. In dimension zero
the unit is the sole field.
