# Explicit convergence to the nonconstant stationary joint block

This note gives a quantitative stationary-solver theorem for the **actual
smooth joint block** of [joint_bv.md](joint_bv.md), at the trivial reference.
It retains every fine Fourier alias. Its physical action includes the
Feynman gauge-fixing term, and its Gaussian precisions remain `6,2`.
The fields, coupling, color metric and spin matrices are unchanged.

The theorem concerns the zero-ghost, zero-antifield physical stationary
equations. The full BV interpretation and its additional terms are
discussed in Section 7. No normalized quantum estimate, large-field
stationary prescription, finite-range approximation, or extension of the
constants to arbitrary backgrounds is asserted. The new point relative
to [the band certificate](nonconstant_band_control.md) is a **convergent
all-mode solver and a bound on its difference from the stationary action**.

## 1. Norms and the full equations

On the periodic continuum torus, let `p_mu=2 pi n_mu/L_mu`, with positive
integer periods in lattice units. Fourier coefficients have the existing
factor `1/|Lambda|`. For each coefficient in a fixed finite exterior
algebra, take the sum of the ordinary complex moduli of its ordered
Grassmann coefficients. Sum these norms over the gauge direction and
color components, or over the gluino spin and color components. The norm
`|| ||_0` is their Fourier sum; `|| ||_1` adds the weight
`1+|p|_2`. On coarse data `|| ||_0` is the corresponding sum on the coarse
Brillouin zone. The combined physical norm is the sum of the gauge and
spinor norms. These are auxiliary norms, not rescaled fields or a new
normalization of the action.

The exterior coefficient norm is submultiplicative with constant one,
independently of the number of generators. Also

$$
1+|p+q|_2\le(1+|p|_2)(1+|q|_2),\qquad
\sum_{\mu=1}^4|p_\mu|\le2|p|_2.
$$

Consequently the weighted Fourier space is a Banach algebra and a
single derivative maps its first norm to its zeroth norm. Products are
formed on the full continuum Fourier lattice, before any optional
finite computation.

Write `H_0` for the physical free stationary operator, `Jv` for its
coarse source, and `N` for the remaining Euler terms:

$$
H_0=
\begin{pmatrix}-\Delta+6B^\dagger B&0\\0&\not\partial+2B^\dagger B\end{pmatrix},
\qquad Jv=(6B^\dagger v_A,\,2B^\dagger v_\chi),
\qquad H_0\phi+N(\phi)=Jv.                         \tag{1.1}
$$

Here `phi=(a,psi)` and the fermion Euler equation uses the existing
ordered pairing `delta psi^T C E_psi`. The factor `g^{-2}` and the common
color metric are stripped from both equations, not from the action.
Explicitly,

$$
\begin{aligned}
N_{A,\mu}(a,\psi)
={}&-\sum_\nu[\partial_\nu a_\nu,a_\mu]
     -2\sum_\nu[a_\nu,\partial_\nu a_\mu]
     +\sum_\nu[a_\nu,\partial_\mu a_\nu]\\
&+\sum_\nu[a_\nu,[a_\mu,a_\nu]]+j_\mu(\psi),\\
N_\psi(a,\psi)&=\sum_\mu\gamma_\mu[a_\mu,\psi].
\end{aligned}                                      \tag{1.2}
$$

The cancellation of the two linear longitudinal derivatives in the
first row uses the Feynman term `||partial dot a||^2/2`. Its nonlinear
terms have not been projected to transverse fields.

## 2. A bound on every alias of the actual Craig weight

The weight already used in
[constant_quartic.md](constant_quartic.md) is the product of the
one-dimensional convolutions `b*b*b*beta`, where `b` is the indicator
of `[-1/2,1/2]` and `beta` is an even nonnegative density of integral
one supported in `[-1/8,1/8]`. Thus

$$
\widehat\rho(p)=\prod_{\mu=1}^4
 \left(\frac{2\sin(p_\mu/2)}{p_\mu}\right)^3
 \widehat\beta(p_\mu),\qquad |\widehat\beta(p_\mu)|\le1.       \tag{2.1}
$$

The values at zero use continuity. Parseval's identity applied to
`exp(i k x)` on the unit interval gives, for every real `k`,

$$
\sum_{l\in\mathbb Z}
 \left|\frac{2\sin((k+2\pi l)/2)}{k+2\pi l}\right|^2=1.
$$

Every summand before squaring has modulus at most one. Its cube is
therefore no larger than its square. Multiplying the four
one-dimensional sums proves the useful **full-alias** bound

$$
\boxed{\sum_{l\in\mathbb Z^4}|\widehat\rho(k+2\pi l)|\le1.}  \tag{2.2}
$$

In particular `B`, `B^dagger`, and `P=B^dagger B` have zeroth Fourier
coefficient-norm operator bound one. No derivative norm of an
unspecified smooth bump occurs here.

Take `k` in `[-pi,pi)^4` and call its physical image `l=0`. If
`|k|_2<=2`, the probability representations give

$$
\frac{2\sin(k_\mu/2)}{k_\mu}\ge1-\frac{k_\mu^2}{24},\qquad
\widehat\beta(k_\mu)\ge1-\frac{k_\mu^2}{128}.
$$

All the factors on these right sides are positive. Expanding their
products, or successively using `(1-x)(1-y)>=1-x-y` for `0<=x,y<=1`,
gives

$$
\widehat\rho(k)
\ge\left(1-\frac{|k|_2^2}{24}\right)^3
    \left(1-\frac{|k|_2^2}{128}\right)
\ge\left(\frac56\right)^3\frac{31}{32}
=\frac{3875}{6912}>\frac12.                         \tag{2.3}
$$

Every nonphysical image obeys `|k+2 pi l|_2>=pi>3`.

## 3. Explicit free stationary inverses

Fix one coarse momentum. In this section abbreviate
`p_l=k+2 pi l` and `rho_l=rho_hat(p_l)` only inside the alias formulas.
The exact equations on the alias sequence are

$$
p_l^2u_l+6\overline{\rho_l}\sum_m\rho_m u_m=f_l,
\qquad
\mathrm i\gamma\cdot p_l\,u_l
 +2\overline{\rho_l}\sum_m\rho_m u_m=f_l.             \tag{3.1}
$$

All sums below contain every nonphysical alias. Formula (2.2) guarantees
their convergence. Eliminate those aliases before solving the physical
one; in particular no inverse of `k^2` is used at `k=0`.

### Boson

Put

$$
g=\sum_{l\ne0}\frac{|\rho_l|^2}{p_l^2},\qquad
z=\sum_{l\ne0}\frac{\rho_l f_l}{p_l^2}.
$$

Then `0<=g<=1/9` and

$$
\begin{aligned}
\left(k^2+\frac{6|\rho_0|^2}{1+6g}\right)u_0
 &=f_0-\frac{6\overline{\rho_0}}{1+6g}z,\\
\sum_l\rho_l u_l&=\frac{\rho_0u_0+z}{1+6g},\\
u_l&=\frac{f_l-6\overline{\rho_l}\sum_m\rho_m u_m}{p_l^2}
 \quad(l\ne0).
\end{aligned}                                      \tag{3.2}
$$

For `|k|_2<=2`, the effective denominator is at least `9/10` by
(2.3). For `|k|_2>=2`, it is at least `|k|_2^2`. It follows that its
inverse is at most `10/9`, and its inverse times `1+|k|_2` is at most
`10/3`. The right side of the first equation in (3.2) has norm at most
`sum_l ||f_l||`, since `6/|p_l|_2^2<=2/3` on the high aliases.
Thus

$$
\|u_0\|\le\frac{10}{9}\sum_l\|f_l\|,
\qquad
\left\|\sum_l\rho_lu_l\right\|
 \le\frac{11}{9}\sum_l\|f_l\|.
$$

On the high aliases `(1+|p_l|_2)/p_l^2<=4/9`. Summing (3.2) with
(2.2) gives

$$
\|(-\Delta+6P)^{-1}f\|_1
\le\left[\frac{10}{3}+\frac49
              +6\frac49\frac{11}{9}\right]\|f\|_0
=\frac{190}{27}\|f\|_0<8\|f\|_0.                  \tag{3.3}
$$

### Majorana spinor

Use the Hilbert norm on the four spin components temporarily within
each fixed color and exterior coefficient. Define the real vector

$$
r=\sum_{l\ne0}\frac{|\rho_l|^2p_l}{p_l^2},\qquad
z=\sum_{l\ne0}\rho_l
             \frac{-\mathrm i\gamma\cdot p_l}{p_l^2}f_l.
$$

Then `|r|_2<=1/3`. The high-alias elimination matrix and physical
Schur matrix are

$$
\begin{aligned}
S&=1-2\mathrm i\gamma\cdot r,
&S^{-1}&=\frac{1+2\mathrm i\gamma\cdot r}{1+4|r|_2^2},\\
L&=\mathrm i\gamma\cdot k+2|\rho_0|^2S^{-1}
  =\mu+\mathrm i\gamma\cdot w,
&\mu&=\frac{2|\rho_0|^2}{1+4|r|_2^2},\quad
w=k+\frac{4|\rho_0|^2r}{1+4|r|_2^2}.
\end{aligned}                                      \tag{3.4}
$$

These are ordinary Hermitian Clifford matrices at real Fourier
momenta. Hence `||S^{-1}||_2<=1` and
`||L^{-1}||_2=(mu^2+|w|_2^2)^{-1/2}`. For `|k|_2<=2`, (2.3)
gives `mu>=9/26`, so `||L^{-1}||_2<3`. For `|k|_2>=2`,

$$
|w-k|_2\le\frac{4|r|_2}{1+4|r|_2^2}\le1,
\qquad \|L^{-1}\|_2\le\frac1{|k|_2-1}.
$$

Consequently `||L^{-1}||_2<=3` and
`(1+|k|_2)||L^{-1}||_2<=9` everywhere, including `k=0`.
The solution formulas are

$$
\begin{aligned}
u_0&=L^{-1}(f_0-2\overline{\rho_0}S^{-1}z),\\
\sum_l\rho_lu_l&=S^{-1}(\rho_0u_0+z),\\
u_l&=\frac{-\mathrm i\gamma\cdot p_l}{p_l^2}
       \left(f_l-2\overline{\rho_l}\sum_m\rho_m u_m\right)
       \quad(l\ne0).
\end{aligned}                                      \tag{3.5}
$$

Writing `sum_l ||f_l||_2` for the temporary mixed norm, the first
right side before `L^{-1}` has norm at most that sum, since `2/pi<1`.
The unweighted bounds for `u_0` and the blocked value are `3` and
`10/3`. The weighted high inverse has bound `1+1/pi<4/3`. Therefore

$$
\sum_l(1+|p_l|_2)\|u_l\|_2
\le\left[9+\frac43+2\frac43\frac{10}{3}\right]
                       \sum_l\|f_l\|_2
=\frac{173}{9}\sum_l\|f_l\|_2.
$$

Finally `||u_l||_{spin,1}<=2||u_l||_{spin,2}` and
`||f_l||_{spin,2}<=||f_l||_{spin,1}`. Sum over all colors, coefficients
and coarse momenta to return to the stated norm:

$$
\| (\not\partial+2P)^{-1}f\|_1
\le\frac{346}{9}\|f\|_0<40\|f\|_0.
$$

Together with (3.3),

$$
\boxed{\|H_0^{-1}\|_{0\to1}\le40,\qquad
       \|J\|_{0\to0}\le6.}                         \tag{3.6}
$$

The constructed boson inverse also belongs to the domain with two
Fourier derivatives: its equation gives
`-Delta u=f-6Pu`, and `P` is bounded in norm zero. Thus the unbounded
linear operator in (1.1) is used on its proper domain.

## 4. All-mode Picard convergence, residual and response

Let `a=||a||_1`, `f=||psi||_1` denote norm bounds in this section.
The SU(2) bracket, the monomial Clifford matrices, and (1.2) give

$$
\begin{aligned}
\|N_A\|_0&\le8a^2+a^3+2f^2,\qquad
\|N_\psi\|_0\le af,\\
\|N(\phi)\|_0&\le8r^2+r^3,\\
\|\mathrm dN(\phi)\|_{1\to0}&\le16r+3r^2,\qquad
\|\mathrm d^2N(\phi)\|_{1,1\to0}\le16+6r
 \quad(\|\phi\|_1\le r).
\end{aligned}                                      \tag{4.1}
$$

For the quadratic gauge terms, bound each differentiated product by
the product of first norms, with the factor two from the sum of four
Fourier derivatives; the three coefficients `1,2,1` give `8`. The
cubic gauge force has norm at most `a^3`. The current and its derivative
have bounds `2f^2` and `4f`; differentiating the spinor product gives
`f delta a+a delta f`. These explicit estimates prove every line in
(4.1), including the polarized derivative bounds.

Fix the numerical ball and coarse data bound

$$
\boxed{r=\frac1{2560},\qquad \|v\|_0\le\frac1{1228800}.}    \tag{4.2}
$$

The following iteration uses the complete inverse (3.2), (3.5),
without discarding aliases:

$$
\phi_0=0,\qquad
\phi_{n+1}=H_0^{-1}(Jv-N(\phi_n)).                  \tag{4.3}
$$

Its first value has norm at most `240||v||_0<=r/2`. On the ball,

$$
40(16r+3r^2)<\frac13,
\qquad
\frac r2+40(8r^2+r^3)<r.                           \tag{4.4}
$$

Thus it converges to the unique stationary field in that ball. The
iteration and the fixed point are analytic in the coarse physical
data. This is the same physical stationary germ as in `joint_bv.md`
by uniqueness. Every estimate is independent of all four periods and
of the finite Grassmann algebra.

Let `e_n=H_0 phi_n+N(phi_n)-Jv` be the **full** Euler residual.
For `n>=1`, its exact identity is
`e_n=N(phi_n)-N(phi_{n-1})`; for `n=0`, it is `-Jv`. The geometric
series and (4.4) give

$$
\boxed{\|e_n\|_0\le\frac{3^{-n}}{204800},\qquad
\|\phi_n-\phi\|_1\le\frac3{10240}\,3^{-n}.}        \tag{4.5}
$$

At every field in the same ball, the full linearized stationary
operator has the Neumann inverse bound

$$
\boxed{\|(H_0+\mathrm dN)^{-1}\|_{0\to1}\le60.}      \tag{4.6}
$$

In particular every candidate `tilde phi` in that ball whose full
residual belongs to norm zero satisfies the directly usable stopping
certificate

$$
\boxed{\|\widetilde\phi-\phi\|_1
             \le60\|H_0\widetilde\phi+N(\widetilde\phi)-Jv\|_0.} \tag{4.7}
$$

The contraction proof applies on the segment between the candidate
and the stationary field; it does not assume global convexity or
uniqueness at large fields.

Differentiating (4.3) with respect to the coarse physical variables
gives the tangent recurrence, including the derivative of every
nonlinear factor:

$$
\mathrm d\phi_{n+1}
=H_0^{-1}J-H_0^{-1}\mathrm dN(\phi_n)\mathrm d\phi_n,
\qquad \mathrm d\phi_0=0.
$$

Therefore

$$
\boxed{\|\mathrm d\phi_n\|_{0\to1}\le360,\quad
       \|\mathrm d\phi\|_{0\to1}\le360,\quad
       \|\mathrm d\phi_n-\mathrm d\phi\|_{0\to1}
            \le(360+204n)3^{-n}.}                  \tag{4.8}
$$

For the last inequality the difference recurrence is bounded by
one third of its previous value plus `68*3^{-(n-1)}`; explicitly,
`40(16+6r)*360*(3r/4)<68`. This proves convergence of the response,
as well as convergence of the fields.

## 5. Error in the stationary action

Evaluate the actual fine action and actual Gaussian at `phi_n`:

$$
S_n(v)=S_{\rm fine}(\phi_n(v))+G(v-B\phi_n(v)).
$$

Let `S_lat` denote their value at the stationary field of Section 4,
on this physical slice. For any two points of the ball the nonlinear
Euler derivative has bound `16r+3r^2<1/120`. In the second-order
action remainder, the free gauge kinetic and Gaussian terms are
bounded by `7||delta a||_1^2/2`. The free Majorana kinetic and Gaussian
terms are bounded by `2||delta psi||_1^2`: the spinor symbol has
component norm at most `2|p|_2`. The nonlinear remainder is at most
`||delta phi||_1^2/240`. The stationary first derivative vanishes.
It follows, retaining the original common color metric, that

$$
\frac{g^2\|S(\widetilde\phi)+G(v-B\widetilde\phi)-S_{\rm lat}(v)\|}
 {|\Lambda|\langle T_0,T_0\rangle}
\le4\|\widetilde\phi-\phi\|_1^2.
$$

Here and below the norm of an action is its exterior coefficient
norm. Substituting (4.5) yields the explicit action certificate

$$
\boxed{\frac{g^2\|S_n-S_{\rm lat}\|}
 {|\Lambda|\langle T_0,T_0\rangle}
 \le\frac9{26214400}\,9^{-n}.}                     \tag{5.1}
$$

In particular this is a comparison with the stationary action,
not just a bound on a projected Euler equation.

## 6. A finite nonconstant candidate with a provably nonzero block tail

A finite computation can certify the same full residual. If a Fourier
candidate and all its polynomial Euler products lie in the alias box
`max_mu |l_mu|<=N`, with `N>=1`, everything outside that box is the
remaining `B^dagger` source. From (2.1),

$$
\begin{aligned}
\sum_{\max|l_\mu|>N}|\rho_l|
&\le4\frac{16}{\pi^3}
       \sum_{m=N+1}^\infty(2m-1)^{-3}\\
&\le\frac{16}{\pi^3(2N-1)^2}
 <\frac{16}{27(2N-1)^2}.                           \tag{6.1}
\end{aligned}
$$

The other one-dimensional factors have full sums at most one. Thus
the uncomputed residual is bounded by the last factor in (6.1) times

$$
6\|v_A-B\widetilde a\|_0
       +2\|v_\chi-B\widetilde\psi\|_0.              \tag{6.2}
$$

The norm of the retained residual must still be added. A solver may
enclose its finite weight multipliers by rigorous integration; no
uncomputed block tail is set to zero.

Here is an example that needs no such numerical integration. On
periods `L_1=L_2=32`, use the fields of the preceding nonconstant
certificate with all three amplitudes equal to `t=1/10^8`:

$$
\widetilde a_2=t\cos(\pi x^1/16)T_0,\qquad
\widetilde a_3=t\cos(\pi x^2/16)T_1,\qquad
\widetilde\psi=t\cos(\pi x^2/16)e_1T_1\eta.
$$

All other gauge and spinor components vanish. The exterior generator
`eta` has coefficient norm one. Set the **actual** coarse data to

$$
v_A=\frac{11}{10}B\widetilde a,\qquad
v_\chi=B\widetilde\psi.                             \tag{6.3}
$$

These are nonconstant, noncommuting gauge fields. Their divergence
vanishes. Equation (2.2) gives
`||v||_0<=16t/5<1/1228800`, and
`||tilde phi||_1<=15t/4<1/2560`, using `pi<4`.
The exact residual is

$$
e_A=E_A(\widetilde\phi)-\frac35P\widetilde a,
\qquad e_\psi=E_\psi(\widetilde\phi),                \tag{6.4}
$$

where `E` is the complete fine gauge-fixed Euler derivative, including
the derivative and interaction terms. The full Fourier norm bounds
of the earlier band calculation, with `Omega<1/4`, give

$$
\begin{aligned}
\|e\|_0
&\le\left(\frac t8+5t^2+8t^3\right)
       +\left(\frac t4+2t^2\right)+\frac65t\\
&=\frac{63}{40}t+7t^2+8t^3.
\end{aligned}
$$

Consequently (4.7) gives the exact rational certificate

$$
\boxed{\|\widetilde\phi-\phi(v)\|_1
 \le60\left(\frac{63}{40\cdot10^8}
                   +\frac7{10^{16}}+\frac8{10^{24}}\right)
 <\frac1{10^6}.}                                   \tag{6.5}
$$

The action error for this explicit candidate is therefore below
`4/10^12` in the units of (5.1). It has an infinite block residual,
despite its finite field support. For example, the direction-2,
color-0 coefficient at fine momentum `(33 pi/16,0,0,0)` is exactly

$$
-\frac{3t}{10}\,
 \widehat\rho(33\pi/16,0,0,0)
 \widehat\rho(\pi/16,0,0,0).                        \tag{6.6}
$$

The fine Euler polynomial has no such mode. The first weight in
(6.6) is negative and nonzero: its sinc factor is cubed, and

$$
\widehat\beta(33\pi/16)
 \ge1-\frac{(33\pi/16)^2}{128}
 >\frac{959}{2048}>\frac14,\qquad
\left|\frac{2\sin(33\pi/32)}{33\pi/16}\right|>
\frac1{66}.
$$

The second weight is at least `7/8` by the support estimate of the
band note. Thus the coefficient (6.6) is strictly greater than
`21t/(320*66^3)`. Projecting the residual to the physical image
would wrongly erase this known nonzero term. This is an omitted-block
negative control in addition to the omitted nonlinear Euler control
of `nonconstant_band_control.py`.

## 7. The Ward response and the gauge-fixing/BV terms

For the ordinary physical continuum transformations

$$
R_A=-\psi^TC\gamma_\mu\xi,\qquad
R_\psi=-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu F_{\mu\nu}\xi,
$$

define the evaluated approximate coarse variation to be `B R(phi_n)`.
This is a specified physical variation; the complete induced BV
generator also contains the ghost and antifield responses.
The exact residual identity is

$$
\begin{aligned}
g^2\delta_nS_n
={}&\int\langle\partial\cdot a_n,\partial\cdot R_A(\phi_n)\rangle\\
&+\langle e_{A,n},(\mathrm d\phi_n)BR|_A-R_A\rangle
  +\big((\mathrm d\phi_n)BR|_\psi-R_\psi\big)^TCe_{\psi,n}.
\end{aligned}                                      \tag{7.1}
$$

The last two contractions include integration and the invariant color
pairing. In (7.1) the first line has **not** been discarded: physical
SYM invariance alone does not make the Feynman gauge-fixed action
invariant. The norm bounds are

$$
\|R(\phi_n)\|_0\le(4r+r^2/2)\|\xi\|,\qquad
\|(\mathrm d\phi_n)BR-R\|_0
   \le361(4r+r^2/2)\|\xi\|.
$$

Combining these with the full residual (4.5) proves

$$
\boxed{
\frac{\left\|g^2\delta_nS_n
 -\int\langle\partial\cdot a_n,\partial\cdot R_A(\phi_n)\rangle\right\|}
 {|\Lambda|\langle T_0,T_0\rangle\|\xi\|}
\le\frac{361(4r+r^2/2)}{204800}\,3^{-n}.
}                                                   \tag{7.2}
$$

For nonzero `xi` the displayed quotient is defined; the undivided
inequality includes `xi=0`. The remaining gauge-fixing contribution
has the separate bound `2||a_n||_1||psi_n||_1<=r^2/2` in these units.
It vanishes at a transverse evaluation, but Picard iteration is not
assumed to preserve transversality.

For a full BV approximation one must additionally use all canonical
slots in the off-stationary identity (5.1) of
[stationary_residual_control.md](stationary_residual_control.md).
The present physical inverse and response estimates do not supply
the missing ghost, antifield or rigid-ghost derivative bounds.
In particular the first line of (7.1) is not renamed a solver error
or declared zero by a physical-only master-equation claim.

The replay checks the Clifford Schur identities, the rational
contraction/response/action constants, the complete nonconstant fine
Euler polynomial used in (6.4), the actual-block tail sign and lower
bound (6.6), and the finite residual certificate. Its alias formulas
are symbolic: it does not replace Craig's bump by a chosen numerical
kernel or assert a numerical evaluation of the infinite stationary
solution.

[Exact replay](nonconstant_stationary_control.py)
