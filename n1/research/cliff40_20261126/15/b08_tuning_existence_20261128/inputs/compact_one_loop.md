# C09: the actual compact Wilson–Majorana one-loop coefficient

This note uses exactly the Wilson gauge action, one adjoint Majorana
field, thermal spin structure, hopping normalization and normalized
three-to-one block of `../scope_and_packets.md` and
`../exact_blocking.md`. The assertion concerns the complete one-loop
ultraviolet logarithm and its actual compact-fiber matching. It does
not assert an interacting critical trajectory or a remainder bound
uniform along infinitely many physical scales.

## 1. Coupling, physical spacing, and the infrared prescription

The original spacing is `a`. The classical gauge coefficient is

\[
 \frac{S_W(U)}{g_a^2},\qquad
 S_W=2\sum_p(2-\operatorname{tr}_{\mathbf2}U_p),\qquad
 S_{\rm YM}(A)=\frac14\int F^a_{\mu\nu}F_a^{\mu\nu}.
                                                               \tag{1}
\]

Sampling a smooth connection gives the coefficient one in front of
`S_YM`. Define the one-loop renormalized coupling by the coefficient
of this local gauge-invariant term at a nonzero physical momentum
subtraction scale `mu`. Subtract the common finite continuum
background response in that prescription. Then

\[
 [g_R(\mu)^{-2}-g_a^{-2}]_{\rm one\ loop}
 =-\frac6{(4\pi)^2}\log\frac1{a^2\mu^2}
       +c_W+r_a,\qquad \lim_{a\downarrow0}r_a=0.           \tag{2}
\]

The finite regulator constant `c_W` is fixed by this subtraction; it
is not assumed to vanish. Equation (2) is a statement about the
one-loop coefficient, not about the full nonperturbative physical
expectation. The corresponding beta coefficient is

\[
                \mu\frac{dg_R}{d\mu}\bigg|_{\rm one\ loop}
                         =-\frac{6g_R^3}{(4\pi)^2}.       \tag{3}
\]

This coefficient is calculated on the **massless perturbative
branch**: the tree-level dimensionless bare mass is zero, with its
allowed additive perturbative mass counterterm treated at the
appropriate subsequent order. The auxiliary mass below is fixed
in physical units. The common real interval `|m|<=1/2592` contains
this calculation and supports all finite block identities; it does
not make (2) uniform in a fixed nonzero dimensionless mass as
`a` tends to zero. Such a fixed mass sends the gluino's physical
mass to infinity and changes the low-energy running. No interacting
critical-mass trajectory is proved here.

The actual finite thermal torus has periodic gauge fields and
antiperiodic temporal gluinos. The free gluino then has no temporal
zero momentum, but constant gauge and holonomy fluctuations still
prevent an unrestricted massless Gaussian saddle of the full
periodic gauge integral. Nonzero external momentum alone does not
remove an internal zero mode in a finite sum.

For defining the ultraviolet coefficient, give the background-
covariant gauge and ghost quadratic operators a positive physical
squared mass `m_IR^2`, and the Dirac fluctuation a positive physical
mass `m_IR`. In fine units these are `a^2 m_IR^2` and `a m_IR`.
Every mode is retained. This is an auxiliary prescription for the
loop coefficient, not a change to the physical Wilson action. When
block coordinates are changed, carry this same full quadratic form
through the change; do not substitute a different coarse pin.

Changing a gauge or ghost mass inserts two additional ultraviolet
inverse powers by the resolvent identity. After the curvature-square
term has been extracted, the difference is ultraviolet convergent.
For the continuum Dirac square, multiplication of its heat kernel by
`exp(-m_IR^2 t)` leaves the curvature-dependent constant heat
coefficient unchanged. Thus the logarithm in (2) is independent of
the infrared mass. This says nothing about the existence of the
massless limit of the finite infrared part.

One may first take the thermodynamic limit with that positive
physical mass and use Brillouin integrals. At fixed physical thermal
periods the same local logarithm follows by Poisson summation.
After five loop-momentum derivatives the curvature-square integrand
is integrable uniformly in the cutoff: the mass controls the
infrared, and the ultraviolet degree has decreased by five.
Integration by parts bounds each nonzero winding term by a
constant times `(1+|ell n|)^(-5)`, summable over four-dimensional
integer winding vectors. Antiperiodic time only multiplies those
terms by `(-1)^(n_0)`. Their finite continuum limits therefore add no
ultraviolet logarithm. Thermal holonomy responses belong to the
finite continuum response that was explicitly subtracted in (2).
They are not equated with a local gauge mass or forced to vanish.

## 2. Actual Wilson symbols and every one-loop hypothesis

In midpoint link coordinates and background Feynman gauge the free
Wilson gauge and ghost denominators are respectively

\[
 \widehat k^2\,\mathbf1_4,\qquad
 \widehat k^2=4\sum_\mu\sin^2(k_\mu/2).
                                                               \tag{4}
\]

At zero bare mass the complete Wilson Dirac symbol is

\[
 D_W(k)=i\sum_\mu\gamma_\mu\sin k_\mu
                  +\sum_\mu(1-\cos k_\mu),
\]

\[
 D_W(k)^\dagger D_W(k)=
 \left[\sum_\mu\sin^2k_\mu+
             \left(\sum_\mu(1-\cos k_\mu)\right)^2\right]\mathbf1_4.
                                                               \tag{5}
\]

The nonnegative expression in (5) vanishes only at `k=0` modulo
`2 pi`: every sine must vanish and the sum of the nonnegative Wilson
terms must be zero. The other fifteen corners have Wilson scalar
mass `2,4,6,8` according to their number of pi entries. The unique
Dirac residue at zero is one. The gauge denominator likewise has
only its required zero. Positive physical infrared masses give
positive denominators everywhere without deleting any mode.

All actual gauge vertices are derivatives of the ordered compact
plaquettes, including the Haar density and the gauge-fixing/ghost
vertices. All actual Majorana vertices are derivatives of the two
adjoint shifts in `D_W`. They are finite trigonometric polynomials
at each fixed order and smooth on the complete Brillouin torus.
Their continuum two-, three- and four-background coefficients can
be checked directly: write each background link as its ordered
exponential, insert a finite linear combination of smooth physical
connections, and differentiate the finite product two, three or
four times with respect to its scalar parameters. The plaquette
expansion starts with `a^2 F`, its action with
`a^4 F^a_(mu,nu) F_a^(mu,nu)/4`, and the covariant shift difference
with `a notnabla`; the Wilson term starts at `a^2`. The Taylor
remainders of these finite products are uniform on any fixed
bounded smooth background family. This verifies the interaction
vertices, not just the free Hessian.

The applicable lattice integral theorem is Adams–Lee,
[arXiv:0709.0781, Sections II–IV](https://arxiv.org/abs/0709.0781).
Its required numerator/denominator smoothness, polynomial continuum
limits, continuum denominator growth, positive denominators,
absence of additional real zeros and infrared convergence have
just been checked. For the complete background two-point response,
background gauge covariance cancels the integrated degree-zero
momentum term, and the coordinate reflections cancel the degree-one
term in the infinite-volume local response. Subtracting these
Taylor terms from the complete integrand leaves logarithmic degree
zero. Higher Taylor terms are convergent. On a finite thermal torus
this statement is applied after separating the finite continuum
holonomy response as in Section 1; a finite-volume constant
response is not asserted to vanish.

Common denominators and adjugate numerators put the finite matrix
gauge and Dirac contributions into the theorem's scalar-integral
form. The Majorana half-power is applied after the full four-spinor
trace. Thus the coefficient of the logarithm is the corresponding
continuum coefficient of these actual Wilson vertices. The
background change-of-variables identities are those of the
original gauge-invariant compact integral; the method is described
in [Lüscher–Weisz, hep-lat/9504006](https://arxiv.org/abs/hep-lat/9504006).
No all-orders or nonperturbative conclusion from that paper is
needed here.

## 3. Complete numerical coefficient and finite Wilson factor

For the continuum background covariant derivative, write
`Omega_(mu,nu)=[nabla_mu,nabla_nu]`. The three full quadratic
operators are

\[
 (K_1)_\mu{}^\nu=-\nabla^2\delta_\mu{}^\nu-2\Omega_\mu{}^\nu,
 \quad K_0=-\nabla^2,
 \quad K_{1/2}=-\nabla^2-\tfrac12\gamma^{\mu\nu}\Omega_{\mu\nu}.
                                                               \tag{6}
\]

For `K=-(nabla^2+E)` on flat space the integrated curvature-square
heat term is

\[
 \frac1{(4\pi)^2}\int\operatorname{tr}
          \left(\frac1{12}\Omega_{\mu\nu}\Omega^{\mu\nu}
                                      +\frac12E^2\right).
                                                               \tag{7}
\]

This is [Vassilevich, equation (4.28)](https://arxiv.org/abs/hep-th/0306138).
The vector trace of `E^2` is `-4 Omega_(mu,nu) Omega^(mu,nu)`;
the full spinor trace is `-2 Omega_(mu,nu) Omega^(mu,nu)`.
The gauge, ghost, and full Dirac-square coefficients and their
actual statistical weights are consequently

| Factor | Heat coefficient relative to the adjoint curvature trace | Effective-action weight |
|---|---:|---:|
| Four gauge components | `4/12-2=-5/3` | `1/2` |
| Complex ghost pair | `1/12` | `-1` |
| Four-component Dirac square | `4/12-1=-2/3` | `-1/4` |

The combined weighted coefficient is

\[
             -\frac56-\frac1{12}+\frac16=-\frac34.       \tag{8}
\]

The Pauli normalization gives
`tr_ad(Omega_(mu,nu) Omega^(mu,nu))=-2 F^a_(mu,nu) F_a^(mu,nu)`.
The minus sign in the proper-time expression for `log det` then
gives, relative to (1),

\[
 \text{gauge plus ghost}: -\frac{22}{3},\qquad
 \text{one adjoint Majorana}:+\frac43,\qquad
                           -\frac{22}{3}+\frac43=-6.       \tag{9}
\]

All coefficients in (9) multiply
`S_YM log(1/(a^2 mu^2))/(4 pi)^2`. The elementary Clifford traces
are checked in the certificate and also in the repository's
`joint_one_loop.py`; only their local trace algebra is used, not
that older note's periodic fermion boundary prescription.

For the actual Wilson regulator the fermion factor is the **finite**
oriented Pfaffian `Pf(C D_W)/Pf(C)`. There is no heat subtraction
and no continuum proper-time factor in the physical measure.
Equation (7) computes its continuum logarithmic coefficient via
the lattice theorem of Section 2. The exact finite factorization is

\[
 \frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}(C)}
 =3^{-6V_c}\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}(C)}
                      \frac{\operatorname{Pf}(CD')}{\operatorname{Pf}(C)},
 \quad L=D_W+Q^\dagger Q,\quad D'=3-3QL^{-1}Q^\dagger.
                                                               \tag{10}
\]

The original hopping-field constant `(2 kappa)^(6V)` is retained
outside (10), with the inverse square-root rescaling on each
original hopping-source row. It is background independent and
cannot change the curvature-square logarithm.

## 4. The actual compact fiber, its saddle, and its complete amplitude

The exact Haar disintegration solves the last fine link on each
three-link coarse edge. Its Jacobian is one. A root-identity forest
gauge fixing can then be used as coordinates on the fine gauge
orbit; its normalized Haar orbit volume is one. After these steps
there are 240 full SU(2) variables per coarse cell. Nothing has
been replaced by a Gaussian or a restricted real integration
domain.

At coarse identity the Wilson action has a unique zero in these
coordinates. Indeed zero action makes every plaquette the identity;
the prescribed coarse edge products make all torus holonomies the
identity; flat transport is then the root-fixed forest transport.
Every free link is the identity. This also excludes a second flat
center-holonomy minimum on this fixed fiber.

The constrained Hessian at that zero has a volume-independent gap.
Here is an elementary bound that suffices. For any free linear link
variation, join its endpoints to their roots along the forest; if
the roots differ, close the loop by the prescribed three-link
coarse edge. The loop has length at most 20. It lies in a
rectangular box with side lengths at most 3,2,2,2, hence diameter
at most 9. Successively contracting its coordinate directions
fills it by at most `20 times 9=180` plaquettes, counted with
multiplicity. The forest variables and the coarse line sum are
zero, so the free variation equals this signed plaquette sum.
Cauchy–Schwarz and the conservative multiplicity bound give

\[
 \sum_{\text{free links}}|A_e|^2
   \le 180^2(16\cdot324)\sum_p|(dA)_p|^2
   =167961600\sum_p|(dA)_p|^2.                           \tag{11}
\]

The factor `16 times 324` bounds the number of such local loops
whose boxes contain a given plaquette: at most sixteen neighboring
coarse root cells, each with 324 original positive links. The
quadratic Wilson action is `sum_p |(dA)_p|^2/2`. Thus (11) is a
strict lower bound for its full constrained Hessian. The other
coordinates are solved finite sums, so all Hessian blocks have
bounded range and bounded row sums.

The local implicit-function theorem now gives a unique nearby
constrained critical point for sufficiently small coarse links.
At each fixed finite volume, compactness supplies a positive action
gap outside a fixed neighborhood of the zero; after making the
coarse neighborhood smaller if necessary, the nearby critical
point is the unique global minimum. The last neighborhood and the
global action gap are only claimed at fixed volume.

At fixed coarse links and finitely many original sources, the
fine amplitude in a local log chart is exactly

\[
\begin{aligned}
 &J_{\rm Haar}(U)\,
 3^{-6V_c}\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}(C)}\\
 &\quad\times\exp\left[-\frac12\chi^TCD'\chi
       +\sqrt3\eta^T F L^{-1}Q^\dagger\chi
       -\frac12\eta^T F L^{-1}C^{-1}F^T\eta\right].       \tag{12}
\end{aligned}
\]

Its exponential is the full finite exterior polynomial. The
all-field fine gap makes every coefficient smooth, even at a
physical Dirac zero. Outside the local chart it is the same global
smooth finite coefficient on the compact fiber.

For each such coefficient, split the integral into a small saddle
neighborhood and its compact complement. The complement is bounded
by a fixed finite constant times `exp(-delta/g^2)` relative to the
minimum. In the neighborhood set the free log variation equal to
`g` times its Gaussian variable, expand the smooth action and
amplitude, and use Gaussian domination. Odd Gaussian terms vanish;
the coefficientwise remainder after its leading saddle term is
bounded by `C g^2` at fixed volume. The same proof after any fixed
number of background or source derivatives has fixed-volume
constants. This proves the ordinary finite-fiber Laplace expansion
of the **actual** integral, with every source in (12) retained.

In particular, its scalar one-loop background term is exactly

\[
 \frac12\log\det H_{\rm fiber}
       -\log J_{\rm Haar}
       -\log\left[3^{-6V_c}
                     \frac{\operatorname{Pf}(CL)}{\operatorname{Pf}(C)}\right]
                                                               \tag{13}
\]

at that minimum, together with the explicit background-independent
Gaussian normalization. A physical coarse Pfaffian is not put into
(12) or (13) before the retained gluino is integrated.

## 5. Coarse composition, finite matching and the limits of the claim

The determinant of a full quadratic form in coarse and fine
coordinates is the fine determinant times the determinant of its
Schur complement. The Jacobian of the coordinate change cancels
between the Hessian determinant and the original density. The
background sources and the auxiliary infrared form from Section 1
are transformed along with the fields. Equation (10) is the
corresponding exact Majorana identity, with its full source version
in (12). Thus (13) plus the remaining coarse one-loop integral is
the original complete one-loop response.

The actual stationary coarse vertices meet the lattice theorem's
hypotheses as well. The fine gauge gap (11), finite range and a
small exponential-weight conjugation give an exponentially decaying
fine inverse. Implicit differentiation of the saddle produces the
coarse quadratic, cubic and quartic vertices as finite sums of the
original local vertices and this inverse. They have fixed-order
exponential locality. The coarse Schur complement has no additional
real zero: a zero would lift to a non-gauge zero of the original
Wilson Hessian. Near momentum zero its covariance residue, in
coarse link-log units, is exactly

\[
                   3^{-4}\,3^2\,\frac9{p^2}=\frac1{p^2}.
                                                               \tag{14}
\]

Here the factors are respectively the normalized Fourier-volume
change, the three-link line sum squared, and the fine inverse at
momentum `p/3`. All other aliases are regular at fixed block ratio
three. The coarse variable is the connection integrated over the
coarse link, not a connection averaged over a cell. Exact coarse
gauge covariance completes the leading Maxwell term to the
Yang–Mills cubic and quartic vertices. The actual gauge edge block
has the Wilson coordinate symmetries in its local bulk symbols.

The full retained gluino inverse, where a temporary physical
inverse is allowed for checking the formula, is

\[
                    (D')^{-1}=\frac13+rac13QD_W^{-1}Q^\dagger.
                                                               \tag{15}
\]

In normalized Fourier coordinates the zero-alias value of `Q` is
one. Since `D_W(p/3)^{-1}` has residue `3/(i gamma p)`, (15) has
unit Dirac residue. The exact Pfaffian identity and the fine gap
exclude additional zeros of `D'`. Analyticity and locality follow
from the same fine inverse theorem. Expanding the covariant shifts
and forest paths on smooth connections verifies the minimally
coupled Dirac vertex with this residue; all Wilson and averaging
corrections have additional powers of the physical spacing.
These checks establish the actual coarse denominator and vertex
hypotheses rather than infer them from determinant factorization
alone.

The positive infrared pin can be removed in the fine contribution:
its gauge inverse changes by a bounded constant times
`a^2 m_IR^2`, and its lifted Dirac inverse by a bounded constant
times `a m_IR`. The fixed-order exponentially local vertex sums
have the same continuity. This recovers (13) for the actual
massless fiber, while retaining every coarse physical zero mode.

In a common subtraction convention the isotropic local gauge
coefficient assigned to one exact step consequently obeys

\[
 [g_{3a}^{-2}-g_a^{-2}]_{\rm one\ loop}
 =-\frac6{(4\pi)^2}\log9+c_W-c_{\rm coarse}.              \tag{16}
\]

The finite coarse constant is defined by its actual coarse
vertices, or equivalently by the local curvature-square coefficient
of (13). It is not evaluated numerically here and is not set equal
to zero. If a choice of forest/source coordinates generates other
finite local tensor coefficients, those are retained in the exact
coarse density; they are not folded into the universal isotropic
logarithm. Their compensation follows from the full composition,
not from a presumed symmetry of the averaging paths.

The original thermal symmetry permits a vacuum term, a scalar
gluino mass, separate temporal/spatial gluino kinetic coefficients,
and separate electric/magnetic gauge kinetic coefficients.
Orientation reversal at zero theta forbids a pseudoscalar mass and
a theta term. The local bulk one-loop logarithm calculated above
is isotropic; thermal nonzero windings give finite infrared terms.
The Wilson mass is allowed and receives additive relevant
renormalization. No axial Ward identity removes it. The finite
blocked scalar bilinear and higher source terms are all retained.
Finding the interacting critical mass or controlling its trajectory
is not proved here.

The completion claim is precisely the complete coefficient six,
its actual full Wilson factors, and the compact-fiber bridge with
the same normalization and thermal prescription. There is no
claim of a Gaussian expansion of the full massless finite torus,
no claim that (16) consists only of a logarithm, and no uniform
many-scale interacting remainder estimate.
