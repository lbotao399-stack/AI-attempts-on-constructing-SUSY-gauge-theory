# A fractional source moment on the original noncommuting thermal fibers

Issue #305; `overlap-adjoint-20261205`; adjoint overlap, C14 supplier.
Input main: `35deed1870084fb8284d09dd254b9b13c4f57685`.
Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro, `/root/overlap`.
Date: 5 December 2026, Asia/Shanghai. Internal AI research; distinct review
is recorded separately. No milestone or score change is claimed.

## 1. Statement on an actual full-dimensional gauge tube

Use precisely the massless Pfaffian `p`, same-field compensated weight
`G_3=p_{1/N}^3 p_{sqrt(3)/N}/p_{sqrt(2)/N}^3`, terminal top density `T_b`,
rank `r=12*32^4`, and the original conditional Haar coordinates of
[the noncommuting-fiber theorem](thermal_resonance_noncommuting_fibers.md).
Here `N=32b`, `b=3^j`, and the gauge coupling follows its original running
family. Keep the diagonal period-three field with
`h=sqrt(9/(40 beta))` from
[the rough resonance](thermal_resonance_rough_energy.md).

The holonomy ball may be fixed, once and for all, sufficiently small.
Choose its radius to be

\[
 \operatorname{rad}(\mathcal B)
 =2^{-120}\exp(-2^{43}-2^{40}),\qquad
 c=2^{-40}\operatorname{rad}(\mathcal B).
 \tag{1}
\]

Take the fixed helical amplitude between zero and `c`, including a nonzero
choice. On every link retain all the independent coordinates specified in
the existing chart, with exactly the bounds

\[
 \|y_\ell^\parallel\|\le c/N,\qquad
 \|y_\ell^\perp\|
 \le\frac{c}{N\sqrt{1+\beta+\log N}}.
 \tag{2}
\]

As in that chart, omit only the redundant parallel coordinate at one
marked link per axis, because its coordinate is already the holonomy.
All independent link coordinates vary in this full-dimensional tube; all
spinor coordinates, source coefficients, and saturated zero-mode
coefficients remain in its integrand. The complementary gauge fields
remain in the original global model and are not bounded by this theorem.
The tube has positive product Haar volume at every sufficiently large
fixed cutoff. The extraordinarily small radius in (1) is a conservative explicit choice,
not an assertion that it is optimal.

There is a finite constant `C_r`, independent of `N` and of every allowed
choice of the transverse coordinates in (2), such that

\[
 \frac{\displaystyle\int_{\mathcal B}
    p\left(\frac{T_b}{p}\right)^{6/5}
                    d\mu_\beta(\alpha\mid y)}
      {\displaystyle\int_{\mathcal B}
    p\,d\mu_\beta(\alpha\mid y)}
 \le C_r.
 \tag{3}
\]

Ratios in (3) are read almost everywhere on the invertible fields. The
proof below shows that the zero set of `p` has conditional Haar measure
zero on each such fiber. All original undivided source polynomials keep
their values there.

For every original terminal coordinate word `I_J`, every bounded gauge
spectator of supremum norm at most one, and every measurable exceptional
set contained in this tube, the original unrestricted vacuum normalization
therefore obeys

\[
 \frac{\int_{\rm exceptional}|I_J|\,d\mu_\beta}{Z_0}
 \le 2^r3^{r/2} C_r^{5/6}
       \left(\frac{\int_{\rm exceptional}p\,d\mu_\beta}{Z_0}
       \right)^{1/6}.
 \tag{4}
\]

For bounded arbitrary terminal rows, multiply the right side by their
original exterior coefficient norm. Thus (4) includes every degree,
coincident contact, and zero-mode-saturated coefficient in the original
finite terminal algebra. This supplies a quantitative exceptional-set
transfer on a source-sensitive neutral-resonance family. Its exponent is
`1/6`; it does not invoke the divergent cubic moment.

## 2. A full-operator holomorphic compensated bound

The proof uses complete matrices throughout. Write `chir` for the original
chirality matrix. The exact Ginsparg--Wilson identity gives, also under
holomorphic continuation of the link coordinates,

\[
 D_m\,\mathrm{chir}\,D_m\,\mathrm{chir}
 =m^2+(1-m^2)D\,\mathrm{chir}\,D\,\mathrm{chir}.
 \tag{5}
\]

Since `p_m^2=det(CD_m)` with the fixed orientation, taking a further square
eliminates the constant charge-matrix determinant. Consequently the
fourth power of the actual quotient `p/G_3` is exactly the determinant of

\[
 \frac{
 (D\,\mathrm{chir}\,D\,\mathrm{chir})
 [D\,\mathrm{chir}\,D\,\mathrm{chir}
       +2N^{-2}(1-D\,\mathrm{chir}\,D\,\mathrm{chir})]^3}
 {[D\,\mathrm{chir}\,D\,\mathrm{chir}
       +N^{-2}(1-D\,\mathrm{chir}\,D\,\mathrm{chir})]^3
  [D\,\mathrm{chir}\,D\,\mathrm{chir}
       +3N^{-2}(1-D\,\mathrm{chir}\,D\,\mathrm{chir})]}.
 \tag{6}
\]

The factors in (6) commute, being polynomials or inverses of polynomials
in the same full matrix. A quotient means multiplication by the displayed
inverse factors. It is not a scalar-mode deletion. Subtracting its
numerator from its denominator gives exactly

\[
 N^{-6}(1-D\,\mathrm{chir}\,D\,\mathrm{chir})^3
 [2D\,\mathrm{chir}\,D\,\mathrm{chir}
    +3N^{-2}(1-D\,\mathrm{chir}\,D\,\mathrm{chir})].
 \tag{7}
\]

This sixth-order cancellation is useful in a complex neighborhood, where
the real positive spectral product alone does not provide a bound.

At the central period-three field without the helix or additional local
coordinates, the comparison in the rough-resonance proof is at least
one half of the free singular-value bound for all sufficiently large
cutoffs. There are exactly eight zero modes. The other singular values
are at least `1/(14N)`. For the count of all singular values, including
those eight and every spin and color multiplicity,

\[
 K_t\le12(14Nt+2)^4.
 \tag{8}
\]

For completeness, the free symbol has
`sigma(q)>=|q|/(7 pi)` in the principal momentum cube. If its Wilson
scalar part is negative, each `|q_mu|<pi/2` and
`|sin(q_mu)|>=2|q_mu|/pi`; the free Wilson norm is at most seven.
If that scalar part is nonnegative, `sigma(q)>=1/sqrt(2)` already
implies the same bound. Counting a cube on each of the three shifted
color grids gives `12(7Nt+2)^4`; the factor-two comparison gives (8).
The neutral thermal grid has minimum distance `pi/N`, and the nonzero
charged periodic grids have minimum distance `2pi/N`.

Since `|D_{1/N}|>=max(N^{-1},|D|)` on the real central field, the band
below `1/N` and the dyadic bands above it give

\[
 \begin{aligned}
 N^{-6}\operatorname{Tr}|D_{1/N}|^{-6}
 &\le786432+9720000\sum_{k=0}^{\infty}4^{-k}\\
 &=13746432.
 \end{aligned}
 \tag{9}
\]

The central kernel gap and norm are `H^2>=1/2`, `||H||<=7`.
A rectangle enclosing its positive spectrum, with real sides `1/4,8`
and imaginary sides `-1/4,1/4`, has length less than seventeen.
Its resolvent norm is at most four. A perturbation of `H` of norm at
most `1/8` has resolvent norm at most eight on that contour. The
resolvent identity therefore bounds the overlap perturbation by
`128 ||Delta H||`.

Allow each complex holonomy coordinate to have modulus at most `2^{-20}`.
Multiply the helix and all the additional local exponents by one complex
scalar, of modulus at most `2^{-20}/(16c)`. Their total fundamental
link exponent is bounded using the helix bound and (2).
The nearest-neighbor stencil and
`||exp(A)-1||<=2||A||` for `||A||<=1/2` put the overlap perturbation
below `1/(4N)`. For example, a conservative bound for the kernel
perturbation is `44*2^{-20}/N`, and
`128*44*2^{-20}<1/4`. All three massive matrices in `G_3` remain
invertible in this complex polydisc. Each singular value of the complex
`D_{1/N}` is at least half its value at the real central field.

The matrix in (6) minus the identity now has trace norm at most

\[
 176000\,N^{-6}\operatorname{Tr}|D_{1/N}^{\rm central}|^{-6}
 \le176000\cdot13746432<2^{42}.
 \tag{10}
\]

Here is the full estimate behind the coefficient. The norm of
`1-D chir D chir` is at most five. In (7) divided by its denominator,
replace the last numerator factor times its final inverse by
`2-3N^{-2}(1-D chir D chir)
 [D chir D chir+3N^{-2}(1-D chir D chir)]^{-1}`.
Its norm is at most twenty-two. The other inverse cube is a product of
six massive inverse matrices and unitary chirality matrices, by (5).
Schatten Holder bounds its trace norm by the sixth Schatten power of
`D_{1/N}^{-1}`. The factor-two singular-value comparison costs `64`.
Thus `5^3*22*64=176000`. No volume factor was introduced.

The determinant inequality `|det(1+A)|<=exp(||A||_1)` applied to (10)
proves the uniform holomorphic bound

\[
 \left|\frac p{G_3}\right|\le\exp(2^{40}).
 \tag{11}
\]

The quotient in (11) is the original analytic Pfaffian quotient, not a
chosen fourth root of (6). The identity (6) only bounds its modulus.

## 3. A strictly positive fourth holonomy derivative

At zero holonomy deviation, the central rough field has precisely the
eight charged zero modes proved by inversion in the period-three cell.
The differentiated cell comparison there says that along the temporal
holonomy direction their singular-value slopes lie above `1/(4N)`
for all sufficiently large cutoffs. This is the free slope `1/(2N)`
with a relative error bounded by a constant times `|h|`; `h` tends to
zero. This uses the already proved finite-cell derivative estimate,
not a finite numerical fit or a new field restriction.

For a squared singular value `u` the scalar compensated factor is

\[
 \frac{[u+N^{-2}(1-u)]^3[u+3N^{-2}(1-u)]}
 {[u+2N^{-2}(1-u)]^3},
\]

whose value at zero is `3/(8N^2)`. Therefore the eight vanishing factors
give a coefficient of the fourth power of temporal holonomy in `p/G_3`
at least `1/36`. The full Pfaffian Taylor expansion starts at degree at
least four: its eight null Grassmann directions at the central field
require at least four varied quadratic factors in the undivided Berezin
polynomial. The cone lower bound and the spectral product give the
stated positive coefficient at that degree. The other factors contribute
at least `exp(-2^{42})`:
the logarithmic compensated cost of that complete nonzero list is at
most

\[
 \frac12\left(786432\,14^6+12960000\right)<2^{42},
 \tag{12}
\]

using its minimum `1/(14N)`, (8), and the exact bound
`log(g(u)/u)<=2/(N^6u^3)` from
[the compensated comparison](compensated_physical_mass.md).
The list is used only to estimate the full product (6); all its factors
remain in the Pfaffian.

It follows that the central fourth derivative is at least
`(2/3)exp(-2^{42})`, and hence at least `exp(-2^{43})`.
For a check on normalization, at the exactly flat field the charged
eight-mode contribution has fourth derivative exactly `32/3` before
multiplication by the positive nonzero-mode quotient.

Cauchy's derivative bounds from (11), on the polydisc of radius
`2^{-20}`, show that moving from the central holonomy to any point
of the ball (1) changes this fourth derivative by at most

\[
 15360\,\exp(2^{40})(2^{20})^5
                    \operatorname{rad}(\mathcal B)
 <\frac14\exp(-2^{43}).
 \tag{13}
\]

Cauchy's estimate in the extra complex scalar, followed by the fourth
holonomy derivative estimate, shows that turning on the full helix and
all the local coordinates in (2) changes it by at most

\[
 12288\,\exp(2^{40})(2^{20})^5c
 <\frac14\exp(-2^{43}).
 \tag{14}
\]

Both inequalities follow immediately from (1). All real fields on these
fibers therefore satisfy

\[
 \partial_{\alpha_4}^{4}\left(\frac p{G_3}\right)
 \ge\frac12\exp(-2^{43})>\exp(-2^{44}).
 \tag{15}
\]

This is an actual uniform holonomy estimate for the complete Pfaffian
quotient on a full-dimensional noncommuting gauge tube. No generic
transversality assumption was added.

## 4. Sublevel volume and the original weighted fiber

An elementary divided-difference bound suffices. If a real four-times
differentiable function on an interval has fourth derivative at least
`a>0`, its set where its absolute value is at most `u` has length at
most `20(u/a)^{1/4}`. To verify the constant, from a measurable set of
length `l` one can select five points with pairwise separation at least
`l/10`, by successively excluding intervals of length `l/5`.
The absolute fourth divided difference is at most
`u(10/l)^4 sum_{j=0}^4 1/(j!(4-j)!)`.
The sum is `2^4/4!`, whereas the mean-value formula bounds that divided
difference below by `a/4!`. Rearranging gives the stated twenty.
Approximate measurable sets from within when endpoint choices are needed.

Apply this on every temporal line in `mathcal B`, using (15), and
integrate the other three holonomies. The ordinary four-dimensional
volume of the set `p/G_3<=u` is bounded by a fixed constant times
`u^{1/4}`, uniformly in the cutoff and transverse coordinates.

The original weight must also be retained. The exact argument in
[the noncommuting-fiber theorem](thermal_resonance_noncommuting_fibers.md)
gives a uniform bound on the holonomy Hessian of `log(G_3 w_beta)`
on (2). The perpendicular width in (2) is essential: its mixed
second-derivative price is
`C N^2 max||y_perp||^2 (1+beta+log N)`, which is bounded there.
The parallel variations and period-three field are diagonal and keep
the central holonomy periodicity. The original conditional Haar
Jacobian is independent of the holonomies. Thus the weighted density
is an arbitrary real affine exponential times a factor bounded above
and below by constants independent of the cutoff. Its affine slope
is not assumed bounded.

On the outer half of the ball, the actual massless singular value is
bounded below by `d/N` for one fixed `d>0`. The central cone bound,
its next-mode gap, and the much smaller helix and local perturbations
in (1)--(2) prove this simultaneously on that annulus. The original
compensated comparison then gives `p/G_3>=c'>0` there.

For small enough `u`, the sublevel set therefore lies inside the
concentric ball of half the radius. An arbitrary affine tilt causes
no loss: its exponential integral on the whole ball is bounded below
by its integral on a ball of radius one eighth of the original radius,
centered three quarters of the radius in the direction of the tilt.
The affine value there is at least five eighths of the radius times
the slope norm. Its maximum on the inner half ball is at most one
half of the radius times that norm. Dividing shows that the normalized
affine density on the inner ball is at most `8^4/vol(mathcal B)`.
The bounded nonlinear remainder changes this by a fixed factor only.
The estimate for the other `u` follows by the trivial probability
bound one. Consequently

\[
 \frac{\displaystyle\int_{\{\alpha\in\mathcal B:p/G_3\le u\}}
            G_3\,d\mu_\beta(\alpha\mid y)}
      {\displaystyle\int_{\mathcal B}
            G_3\,d\mu_\beta(\alpha\mid y)}
 \le C u^{1/4},\qquad 0<u\le1.
 \tag{16}
\]

In particular the conditional zero set has Haar measure zero. Positivity
of the weights on the chart and monotone convergence justify this last
claim without division at a zero.

The same annulus has a positive uniformly bounded fraction of the
affine-weight integral. Its spherical affine average increases with
radius by the hyperbolic-cosine formula. The fraction is at least the
relative annulus volume before the bounded remainder is restored.
Using `p/G_3>=c'` on it proves

\[
 \int_{\mathcal B}G_3\,d\mu_\beta(\alpha\mid y)
 \le C\int_{\mathcal B}p\,d\mu_\beta(\alpha\mid y).
 \tag{17}
\]

## 5. Fractional moment, contacts, and the remaining global problem

On real fields `0<=p/G_3<=1`. Integrating (16) by layers gives the
explicit endpoint arithmetic

\[
 \frac{\int_{\mathcal B}G_3(p/G_3)^{-1/5}
                         d\mu_\beta(\alpha\mid y)}
      {\int_{\mathcal B}G_3\,d\mu_\beta(\alpha\mid y)}
 \le1+\frac{(1/5)C}{1/4-1/5}=1+4C.
 \tag{18}
\]

The full-field bound `T_b<=C_r G_3`, followed by (17)--(18), proves
(3). More generally the proof gives every power strictly between one
and `5/4`. No assertion at `5/4` follows from (16).

Integrate (3) in every transverse coordinate with its original measure.
Then apply Holder with exponents `6/5` and `6`, and use

\[
 |I_J|\le2^r3^{r/2}T_b
\]

from [the complete terminal-source identity](terminal_normalization_equivalence.md).
This gives (4), first with the restricted tube vacuum and then with the
original `Z_0`. Explicitly the latter step gains the factor equal to the
vacuum probability of the tube to power `5/6`, which is at most one.
All the source contacts and all degrees come from that exact undivided
identity; none is reconstructed from a covariance after dropping kernels.

This tube is in the index-zero component. The theorem includes its exact
neutral zero-mode strata and their saturated polynomial values. It makes
no absolute-continuity claim on the separate charged components, on which
the vacuum vanishes on open sets. They remain in the original global
model and require their own source estimates. Nor is the probability of
this tube asserted to tend to one. A global chart cover with controlled
overlaps, or a bound for its complement in original vacuum units, is still
required for C14. B08.5, C15--C18 and all scores therefore remain open or
unchanged at their previously assessed status.

The exact scalar checker verifies (7), the free charged quartic
normalization, constants (9)--(14), the divided-difference constant,
and the `6/5,6` exceptional-set exponents. Those finite identities do
not certify the analytic chart theorem; its proof is the argument above
and must pass the distinct scope review.

Signed: ChatGPT GPT-6 Astra Pro, `/root/overlap`.
