# A nonconstant joint-block certificate with all omitted modes retained

This construction uses the **smooth component average of the joint block**,
not the compact-link reconstruction or its unit-cell gluino kernel. It
keeps that block's Gaussian precisions `6,2`. The approximation below is
a specified Fourier-band lift, not a solution of its stationary equation.
Its sharp Fourier projection has nonlocal spatial support. No finite-range
or exponential-locality claim is made for this approximation.

The result is an exact residual/response formula and a numerical classical
Ward bound for nonconstant, non-Abelian band data. The complete omitted
Euler modes enter the certificate. There is no comparison estimate to the
exact stationary action and no quantum Ward conclusion.

## 1. The physical gauge-fixed action and its gauge-fixing term

Work at the trivial reference on the periodic continuum torus with positive
integer periods `L_mu`, in unit lattice spacing. Its volume equals the
number `|Lambda|` of coarse sites. At zero ghosts and antifields, the fine
physical action in [joint_bv.md](joint_bv.md) is

$$
g^2S_{\rm fine}(a,\psi)
=\frac12\int\sum_{\mu<\nu}\langle F_{\mu\nu},F_{\mu\nu}\rangle
 +\frac12\int\psi^TC\gamma^\mu\nabla_\mu\psi
 +\frac12\int\langle\partial^\mu a_\mu,\partial^\nu a_\nu\rangle.
$$

The last term is the existing Feynman gauge-fixing term. The physical
continuum SYM variations are

$$
\delta a_\mu=-\psi^TC\gamma_\mu\xi,\qquad
\delta\psi=-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu F_{\mu\nu}\xi.
$$

The ordinary SYM part is invariant, by its continuum Clifford, Fierz and
Bianchi identities. The physical gauge-fixed action alone instead obeys

$$
g^2\delta S_{\rm fine}
=\int\langle\partial^\mu a_\mu,
                    \partial^\nu\delta a_\nu\rangle.       \tag{1.1}
$$

Thus its fine defect vanishes at any divergence-free gauge field, even if
the variation itself has nonzero divergence. This distinction is needed
outside the constant sector. The result below is a physical action-Ward
certificate on that stated field region; it does not assert that the
physical gauge-fixed action has a standalone global SUSY symmetry or
replace the ghost terms of the full BV identity.

Use the existing epsilon basis `[T_a,T_b]=epsilon_{abc}T_c`. Its invariant
color metric is `delta_ab <T_0,T_0>`. This **existing** common factor is
displayed in all numerical bounds below, not set to a new value. The spin
matrices and charge conjugation matrix are those of the other replays.

## 2. A uniformly bounded lift from the actual smooth block

The momenta are `k_mu=2 pi n_mu/L_mu`. Fourier coefficients use `1/|Lambda|`
times the continuum integral, or the coarse-site sum, respectively. Let
`P_Omega` retain exactly the modes with

$$
|k|_1\le\Omega,\qquad 0\le\Omega\le\frac4{13}.
$$

Write `rho_hat(k)=int rho_0(y) exp(i k dot y) dy` for the multiplier of the
Craig-weight average `B`. The weight is nonnegative, has integral one and
support in `[-13/8,13/8]^4`, as in `joint_bv.md`. Therefore, on the retained
band,

$$
|k\cdot y|\le\frac{13}{8}\Omega\le\frac12,\qquad
\operatorname{Re}\widehat\rho(k)
\ge1-\frac12\left(\frac{13\Omega}{8}\right)^2
\ge\frac78,
\qquad |\widehat\rho(k)|\le1.                         \tag{2.1}
$$

Define the approximate lift on **all coarse data** by

$$
\widehat{\widetilde a}(k)
=\frac{\widehat v_A(k)}{\widehat\rho(k)},\qquad
\widehat{\widetilde\psi}(k)
=\frac{\widehat v_\chi(k)}{\widehat\rho(k)}
\quad(|k|_1\le\Omega),
$$

and set every other fine Fourier coefficient to zero. Denote this linear
map by `I_Omega P_Omega`. Its component Fourier `l1` operator norm is at
most `8/7`, independently of every period. Only the retained multipliers
are inverted.

The coarse block of a general fine field includes aliases:

$$
\widehat{Bf}(k)
=\sum_{l\in\mathbb Z^4}
 \widehat\rho(k+2\pi l)\widehat f(k+2\pi l).
$$

For the lift itself this gives `B I_Omega P_Omega=P_Omega`. Its nonlinear
SUSY variation has support at most `2 Omega`, and its Euler derivatives
at most `3 Omega`. Since `3 Omega<=12/13<pi`, these modes do not alias
across a coarse Brillouin boundary. In particular,

$$
I_\Omega P_\Omega B\,\delta\phi(\widetilde\phi)
=P_\Omega\delta\phi(\widetilde\phi).                  \tag{2.2}
$$

This identity is not asserted for fine functions with arbitrary
high-frequency aliases.

Use the actual joint Gaussian to define

$$
\widetilde S(v)
=S_{\rm fine}(I_\Omega P_\Omega v)
  +G((1-P_\Omega)v),\qquad
\widetilde\delta v=B\delta\phi(I_\Omega P_\Omega v).    \tag{2.3}
$$

The estimates below are evaluated at coarse data supported in the
retained band. Then `B tilde phi=v`, so the Gaussian displacement and
its first derivative are **exactly zero**. This cancels the entire
`B^dagger G'` term, including all smooth-block tails; no block tail is
silently projected away. The action still retains the prescribed
Gaussian away from that data subspace.

## 3. The full residual and the exact response mismatch

At the retained data the stripped fine Euler residuals are

$$
\begin{aligned}
e_{A,\mu}
 &=-\partial^\nu F_{\nu\mu}-[a^\nu,F_{\nu\mu}]
   -\partial_\mu\partial^\nu a_\nu+j_\mu(\psi),\\
e_\psi&=\gamma^\mu\partial_\mu\psi
                  +\gamma^\mu[a_\mu,\psi],
\end{aligned}                                        \tag{3.1}
$$

where `a,psi` on the right are the lifted fields. These residuals contain
all Fourier modes, including those outside `P_Omega`. The current and
pairing are the original ones, `j_mu^a=1/2 f^{bac} psi_b^T C gamma_mu psi_c`.

Equation (2.2) gives an especially simple response mismatch. The gauge
variation is linear in the retained spinor, and the derivative part of
the spinor variation is also retained. Thus

$$
\begin{aligned}
(\mathrm d\widetilde\phi)B\delta\phi\big|_A-\delta a&=0,\\
(\mathrm d\widetilde\phi)B\delta\phi\big|_\psi-\delta\psi
 &=-(1-P_\Omega)\delta\psi\\
 &=(1-P_\Omega)\sum_{\mu<\nu}\gamma_\mu\gamma_\nu
                       [a_\mu,a_\nu]\xi .
\end{aligned}                                        \tag{3.2}
$$

Substitute this into the exact residual identity of
[stationary_residual_control.md](stationary_residual_control.md).
Orthogonality of distinct Fourier modes in the torus integral gives

$$
\begin{aligned}
g^2\widetilde\delta\widetilde S
={}&\int\langle\partial\cdot a,\partial\cdot\delta a\rangle\\
&+\int\left[(1-P_\Omega)
       \sum_{\mu<\nu}\gamma_\mu\gamma_\nu[a_\mu,a_\nu]\xi
       \right]^T C\,
       (1-P_\Omega)\gamma^\lambda[a_\lambda,\psi].
\end{aligned}                                        \tag{3.3}
$$

The gradient part of `e_psi` has no omitted mode. The two factors in the
second line are precisely the omitted nonlinear response and omitted
nonlinear Euler derivative. Dropping the omitted Euler derivative would
give the wrong answer.

For divergence-free band data the first line of (3.3) is zero. On coarse
data this condition is simply
`sum_mu k_mu v_A,mu(k)=0`, since the same nonzero scalar `rho_hat(k)`
acts on each direction. It does not require commuting colors or constant
fields.

## 4. Fully explicit, volume-uniform bounds

Use the sum of absolute coefficients in a fixed finite Grassmann algebra,
with its ordered exterior basis. This norm is submultiplicative with
constant one, independently of the number of generators. Use ordinary
complex modulus for its scalar coefficients. No absolute value is
assigned to an odd variable.

In this section `s>=0` is only a Fourier-weight parameter. It is unrelated
to the physical parameter `s=|Lambda|/g^2` used in the reduced quantum notes.
Let `a_s,f_s` be the sums of these norms of all fine gauge or
gluino Fourier components with weights `exp(s |k|_1)`. Sum over gauge
directions and colors for `a_s`, and spin and color for `f_s`. Let
`a_c,s,f_c,s` be the corresponding coarse-data norms. Let `||xi||` be
the sum over its four component coefficient norms. Then

$$
a_s\le\frac87a_{c,s},\qquad f_s\le\frac87f_{c,s}.
$$

The triangle inequality for `|k|_1`, the SU(2) structure constants and
the monomial Clifford matrices give coefficient-norm product bounds
with no lattice-volume factor. On divergence-free data, (3.1) in
particular satisfies the **full** unweighted residual estimates

$$
\|e_A\|\le\Omega^2a_0+3\Omega a_0^2+a_0^3+2f_0^2,
\qquad
\|e_\psi\|\le\Omega f_0+a_0f_0.                      \tag{4.1}
$$

For the quadratic gauge terms, expand the first line of (3.1) using
`partial dot a=0`:

$$
-2\sum_\nu[a_\nu,\partial_\nu a_\mu]
 +\sum_\nu[a_\nu,\partial_\mu a_\nu].
$$

Their summed norms are at most `3 Omega a_0^2`. The cubic term is the
same force as in the constant-sector proof and is bounded by `a_0^3`.
Without the divergence condition, `4 Omega a_0^2` replaces the factor
three. The other bounds use `||j||<=2 f_0^2` and
`||gamma dot [a,psi]||<=a_0 f_0`.

Every omitted Fourier mode has `|k|_1>Omega`. Therefore the second line
of (3.3) has the bound

$$
\boxed{
\frac{g^2\|\widetilde\delta\widetilde S\|}
 {|\Lambda|\,\langle T_0,T_0\rangle\,\|\xi\|}
\le\frac12 e^{-2s\Omega}a_s^3 f_s
\le\frac12\left(\frac87\right)^4
             e^{-2s\Omega}a_{c,s}^3f_{c,s}
}\qquad(\partial\cdot a=0).                         \tag{4.2}
$$

Indeed the omitted commutator two-form has norm at most
`exp(-s Omega) a_s^2/2`, because
`sum_{mu<nu} ||a_mu|| ||a_nu|| <= a_s^2/2`. The omitted spinor Euler
term has norm at most `exp(-s Omega) a_s f_s`. Their integrated pairing
per volume is bounded by the product of their Fourier `l1` norms.
The matrix `C` and each `gamma_mu gamma_nu` have component operator
norm one. These estimates keep the left-fermion pairing order in (3.3).

With `s=0`, all retained coarse data satisfying

$$
a_{c,0}\le\frac1{32},\qquad f_{c,0}\le\frac1{32}
$$

have fine norms at most `1/28`, and hence

$$
\frac{g^2\|\widetilde\delta\widetilde S\|}
 {|\Lambda|\,\langle T_0,T_0\rangle\,\|\xi\|}
\le\frac1{2\,28^4}
=\frac1{1229312}<\frac1{10^6}.                       \tag{4.3}
$$

This covers arbitrary finite Grassmann algebras and **every** integer
period, subject to the stated band and divergence conditions. On small
tori the band may contain only its constant mode; Section 5 gives an
explicit nonconstant case. For `xi=0` the un-divided inequality is zero.

For nontransverse data, retain the first line of (3.3). A sufficient
additional normalized bound is `4 Omega^2 a_0 f_0`; it follows from
`||partial dot a||<=Omega a_0` and
`||partial dot delta a||<=4 Omega f_0 ||xi||`.

The weighted estimate is conditional on the **actual** weighted norms.
Increasing `s` also changes them. Nor can `Omega` be sent to infinity in
this fixed-unit-lattice statement. Its hypotheses supply no control on
rough ultraviolet configurations or normalized quantum insertions.

## 5. A nonzero exact non-Abelian example

Take a torus of period `32` in directions one and two, with any integer
periods in the other directions. Set `k=pi/16` and `Omega=k`. Since
`pi<4`, this satisfies `Omega<4/13`. Use the following real gauge fields
and independent odd amplitudes `eta,zeta`:

$$
\begin{aligned}
a_2(x)&=u\cos(kx_1)T_0,&
a_3(x)&=v\cos(kx_2)T_1,& a_1&=a_4=0,\\
\psi(x)&=w\cos(kx_2)e_1T_1\eta,&
\xi&=\mathrm i e_4\zeta .
\end{aligned}
$$

Here `e_1,e_4` are the existing first and fourth spinor basis columns.
They obey `e_1^T C gamma_3 (i e_4)=1`. The gauge field is divergence
free. Its colors do not commute, and

$$
[a_2,a_3]=uv\cos(kx_1)\cos(kx_2)T_2.
$$

Every mode of this commutator lies outside the retained band. The
corresponding omitted spinor equation is

$$
(1-P_\Omega)e_\psi
=uw\cos(kx_1)\cos(kx_2)\gamma_2e_1T_2\eta.
$$

Their ordered pairing in (3.3) gives

$$
\boxed{
\frac{g^2\widetilde\delta\widetilde S}
 {|\Lambda|\langle T_0,T_0\rangle}
=-\frac{u^2vw}{4}\,\eta\zeta .}                     \tag{5.1}
$$

The factor `1/4` is the exact average of
`cos^2(kx_1) cos^2(kx_2)`. For `u=v=w=1/100`, the coefficient is
`-1/400000000`, nonzero. The coarse field norms are bounded by the fine
ones, `a_0=1/50`, `f_0=1/100`, so this example lies in the ball of (4.3).
Replacing `e_psi` by its retained projection makes the residual pairing
zero and contradicts (5.1).

The replay computes the full Fourier products with no intermediate
projection, the complete fine Euler derivative, the full and projected
physical variations, and the action derivative. It verifies (5.1)
symbolically in `u,v,w,k`, as well as the cancellation of retained block
multipliers in (2.2). It is a calculation in the actual four-dimensional
SU(2) Clifford/color algebra, not an assertion from a scalar model.

## 6. What has and has not been certified

This is an explicit nonconstant Galerkin approximation of the joint
physical Gaussian block, together with its full residual and response
certificate on a specified field region. It does not require numerical
Cartan coefficients. It gives no bound for the difference from the exact
stationary action and does not assert a convergent nonlinear solver.
The sharp projection is spatially nonlocal and is not the finite-range
approximation of the completed compact-link action. It also does not
define a locally gauge-covariant compact-link prescription.

The divergence-free restriction removes a known physical gauge-fixing
term; it is not a replacement for the full ghost/antifield Ward identity.
Extending the theorem to arbitrary nonconstant BV data requires those
additional source and response estimates. A normalized quantum claim
would also require the insertion, Jacobian and boundary controls of
[quantum_ward_control.md](quantum_ward_control.md). This note establishes
neither an all-field estimate nor a continuum construction.

[Exact nonconstant replay](nonconstant_band_control.py)
