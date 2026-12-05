# Higher-loop coupling control and the unchanged collar input

Issue #305; task `overlap-adjoint-20261205`; route `adjoint_overlap`;
criteria C15--C17 and the thermal anisotropy supplier in PR #334.
Human operator: Li Botao. Calculation: OpenAI ChatGPT GPT-6 Astra Pro,
agent `/root/overlap_audit`, 5 December 2026 (Asia/Shanghai).
Input main: `8d84ea810ff80fbbaeec1ecebd250e178dbc9832`.
PR #334 input: `16b0b3c51d608fb81ec1f837f7e1d2f076d66145`.
Donor input: `yang-mills-group/OpenAI-chiral-20261115`
at `986dd35e0c0c930b90b0cd5886fb066ff7126be0`.

**Claim.** Exact finite-step coefficient algebra; explicit conditional
remainder-to-trajectory bounds; an exact collar-jet invariant under every
scalar Wilson-coupling retag; and a quantitative analytic criterion for
the actual anisotropy root. The missing hypotheses are displayed.
No lattice three-loop coefficient, uniform physical remainder, or complete
milestone is claimed. No fermion field or source coefficient is removed.

## 1. Coefficients, finite step, and scheme conversion

The continuum modified-minimal-subtraction scheme based on dimensional
reduction has, for the pure SU(2) vector multiplet, coefficients

\[
 -\frac{6g^3}{16\pi^2},\qquad
 -\frac{24g^5}{(16\pi^2)^2},\qquad
 -\frac{168g^7}{(16\pi^2)^3}
 \tag{1}
\]

in `dg/d log(mu)`. These follow by setting the chiral-matter terms to
zero and `C(G)=2` in Jack--Jones--North,
[hep-ph/9606323, equations (3), (6), (14)--(15)](https://arxiv.org/pdf/hep-ph/9606323).
Their NSVZ expression instead gives `96` at three loops. Its scheme
conversion is discussed further in
[hep-ph/9609325, section 2](https://arxiv.org/pdf/hep-ph/9609325).
These are continuum coefficients. A lattice matching computation is
needed before assigning either three-loop coefficient to this route.

Retain the repository convention `beta=4/g^2`, in the same scheme as
the coupling being differentiated. Multiplication of (1) by `-8/g^3`
gives the three displayed coefficients of `d beta/d log(mu)`:

\[
 \frac3{\pi^2},\qquad
 \frac3{\pi^4\beta},\qquad
 \frac{21}{4\pi^6\beta^2}.                         \tag{2}
\]

For a block of side three, successive differentiation of the flow,
or coefficient matching in its differential equation, gives the
following complete polynomial through `g^8`:

\[
 \begin{split}
 g^2(\mu/3)={}&g^2(\mu)
 +\frac{12\log3}{16\pi^2}g^4(\mu)\\
 &+\frac{48\log3+144(\log3)^2}{(16\pi^2)^2}g^6(\mu)\\
 &+\frac{336\log3+1440(\log3)^2+1728(\log3)^3}
             {(16\pi^2)^3}g^8(\mu)
 +\text{the higher-degree remainder}.                 \tag{3}
 \end{split}
\]

The corresponding inverse-coupling polynomial is

\[
 \beta-\frac{3\log3}{\pi^2}
 -\frac{3\log3}{\pi^4\beta}
 -\frac{21\log3+18(\log3)^2}{4\pi^6\beta^2}.          \tag{4}
\]

The `18(log 3)^2` term is forced by composing the one- and two-loop
flow. It must remain when comparing an actual finite blocking step
with a three-loop differential beta function. Formulae (3)--(4)
identify coefficients; they make no bound on their omitted remainder.

For a different inverse coupling, let `c_0,c_1` denote its finite
matching coefficients, so that its first three terms as a formal
perturbative scheme change are `beta'=beta+c_0+c_1/beta`.
The chain rule and series inversion give the coefficient of
`1/(beta')^2` in `d beta'/d log(mu)`:

\[
 \frac{21}{4\pi^6}+\frac{3c_0}{\pi^4}
                         -\frac{3c_1}{\pi^2}.        \tag{5}
\]

The first two coefficients remain `3/pi^2` and `3/pi^4`.
For example `c_0=0,c_1=3/(4pi^4)` converts (2)'s third coefficient
to `3/pi^6`, the NSVZ value. One-loop finite matching determines
`c_0`; two-loop finite matching is needed for `c_1`. Computing a
continuum three-loop diagram does not determine these lattice finite
parts. In particular the exact bare collar shift
`b=beta+2 kappa` changes the coefficient in (5) by
`6 kappa/pi^4` if it is applied as a coupling-coordinate change;
it cannot be silently omitted from that change of coordinates.

## 2. An explicit bound once the physical beta-function remainder is proved

This section is a conditional analytic theorem. Suppose the matched
running coupling is defined for all `mu>=mu_0`, starts at
`beta(mu_0)=beta_*>0`, and satisfies the actual estimate

\[
 \left|\frac{d\beta}{d\log\mu}
 -\frac3{\pi^2}-\frac3{\pi^4\beta}
 -\frac{21}{4\pi^6\beta^2}\right|
 \le\frac K{\beta^3},\qquad
 \frac K{\beta_*^3}\le\frac3{2\pi^2}.               \tag{6}
\]

`K` is the claimed uniform remainder constant, not a coefficient
inferred from (1). Until (6) is supplied for the original construction,
the following conclusion is not an unconditional lattice bound.
At a possible first exit from `beta>=beta_*`, (6) gives
`d beta/d log(mu)>=3/(2pi^2)>0`, excluding that exit. This derivative
bound then holds throughout the trajectory and `beta` tends to infinity.

Direct multiplication, with no omitted term, gives

\[
 \left(\frac{\pi^2}3-\frac1{3\beta}
                  -\frac1{4\pi^2\beta^2}\right)
 \left(\frac3{\pi^2}+\frac3{\pi^4\beta}
                    +\frac{21}{4\pi^6\beta^2}\right)-1
 =-\frac5{2\pi^6\beta^3}-\frac{21}{16\pi^8\beta^4}.
                                                               \tag{7}
\]

Therefore there is one finite constant `c`, fixed by this same
trajectory, such that at every `mu>=mu_0`,

\[
 \begin{split}
 &\left|\frac{\pi^2\beta(\mu)}3
   -\frac{\log\beta(\mu)}3
   +\frac1{4\pi^2\beta(\mu)}-\log\mu-c\right|\\
 &\qquad\le
 \frac{\pi^2}{3\beta(\mu)^2}
 \left[\frac5{2\pi^6}+\frac{21}{16\pi^8\beta_*}
  +K\left(\frac{\pi^2}3+\frac1{3\beta_*}
                      +\frac1{4\pi^2\beta_*^2}\right)\right].
                                                               \tag{8}
 \end{split}
\]

Proof: subtract `1` from the derivative of the primitive in (8),
use (6)--(7), and integrate its absolute value to infinite `mu`.
The change of variable to `beta` is bounded by
`d log(mu)<=2pi^2 d beta/3`, and
`integral_beta^infinity u^{-3}du=1/(2beta^2)`. These two factors
are exactly the prefactor in (8).

For two loops the truncated differential equation has the exact integral

\[
 \pi^2\big[\beta(\mu_2)-\beta(\mu_1)\big]
 -\log\frac{\pi^2\beta(\mu_2)+1}{\pi^2\beta(\mu_1)+1}
 =3\log\frac{\mu_2}{\mu_1}.                            \tag{9}
\]

If the actual two-loop remainder has modulus at most `K_2/beta^2`
and `K_2/beta_*^2<=3/(2pi^2)`, the corresponding rigorous conclusion is

\[
 \left|\frac{\pi^2\beta(\mu)}3
 -\frac{\log(\pi^2\beta(\mu)+1)}3-\log\mu-c_2\right|
 \le\frac{2\pi^4K_2}{9\beta(\mu)}.                    \tag{10}
\]

Indeed the derivative of the primitive is
`pi^4 beta/[3(pi^2 beta+1)]`, between zero and `pi^2/3`;
integrating the error gives (10). Thus the additional certified loop
changes the controlled tail from `1/beta` to `1/beta^2`.
The two-loop term already forces the ultraviolet coefficient
`(log log(mu))/pi^2` in `beta`. A mere constant shift cannot replace it.

There is also a fully explicit error bound for the single step (4).
Put `b=beta(mu)` and suppose the estimate in (6) holds on the
backwards scale interval wherever `beta>=b/2`, with
`b>=2` and `b^3>=128K`. Then

\[
 \begin{split}
 \left|\beta(\mu/3)-b+\frac{3\log3}{\pi^2}
 +\frac{3\log3}{\pi^4b}
 +\frac{21\log3+18(\log3)^2}{4\pi^6b^2}\right|
 \le\frac{128K+1}{7b^3}.                              \tag{10a}
 \end{split}
\]

Here is an elementary bound for every constant in (10a). Replace
`log 3` in (4) by `s` for `0<=s<=log 3`, and call this displayed
polynomial `beta^(3)(s)` for this calculation. Since `pi>3` and
`log 3<2`, its decrement from `b` is at most
`(1387/3888)s<s/2`. On the region `beta>=b/2`, (6) bounds the
absolute backwards rate by `1711/3888<1/2`. A first-exit argument
therefore keeps both the actual trajectory and this polynomial at
least `b/2` throughout the interval.

Substitution of the polynomial into the three-term backwards
differential equation leaves an integrated absolute residual at most

\[
 \frac1{b^3}
 \left(\frac2{27^2}+\frac7{27\cdot972}
        +\frac2{9\cdot27^2}+\frac4{81}+\frac{56}{972}\right)
 =\frac{965}{8748b^3}<\frac1{8b^3}.                   \tag{10b}
\]

For verification, the exact reciprocal identities are

\[
 \frac1{\beta^{(3)}(s)}
 =\frac1b+\frac{b-\beta^{(3)}(s)}{b^2}
  +\frac{(b-\beta^{(3)}(s))^2}{b^2\beta^{(3)}(s)},
 \qquad
 \frac1{\beta^{(3)}(s)^2}-\frac1{b^2}
 =\frac{(b-\beta^{(3)}(s))(b+\beta^{(3)}(s))}
        {b^2\beta^{(3)}(s)^2}.
\]

Using `0<=b-beta^(3)(s)<=s/2`, `b>=2`, the coefficients in (2) bounded by
`1/3,1/27,7/972`, and integration to `s=2` gives exactly (10b).
The omitted actual beta-function term integrates to at most
`16K/b^3`. The Lipschitz constant of the three-term vector field
on `beta>=b/2` is at most
`12/(pi^4 b^2)+84/(pi^6 b^3)`. Its product with `log 3` is at
most `25/243<1/8`, so its Gronwall factor is at most `8/7`.
Combining these bounds gives (10a). This supplies an actual step
error under (6), rather than estimating it by the last displayed
perturbative coefficient.

For discrete steps the same distinction has an elementary exact bound.
Suppose their inverse couplings obey `b_j>=b_J+c(j-J)` for `j>=J`,
where the positive `c` is a proved growth margin. Then

\[
 \sum_{j=J}^{\infty}\frac{K_2}{b_j^2}
 \le K_2\left(\frac1{b_J^2}+\frac1{c b_J}\right),
 \qquad
 \sum_{j=J}^{\infty}\frac K{b_j^3}
 \le K\left(\frac1{b_J^3}+\frac1{2c b_J^2}\right).      \tag{11}
\]

These follow by bounding all but the first term by the decreasing
integral. They bound summed step defects. To bound the difference of
actual nonlinear trajectories one also needs their stability; the
donor supplies a precise conditional version in the next section.

## 3. What the actual donor analytic estimate does and does not supply

The following statements were read directly at the pinned donor commit:

* `YM/CF/Vp929/Stage/API.lean`, `Certified.cost`, `.analytic`, `.real`;
  Git blob `14b1f16e48d8413072b9451d36e1478750a354db`.
* `YM/CF/Vp929/Stage/Strut.lean`, `chiPost` (spelled `χPost`) and
  `chi_tame`; Git blob `dde35ca685f91714ec6799a7178f5515b5a1102c`.
* `YM/CF/Vp929/Stage/Prices.lean`, `chill_bound`, `Prices`,
  `eventual_prices`, `prices_sum`;
  Git blob `04fdc5dc7cfc0f7d85a5cedec94e3971e890d5bb`.
* `YM/CF/Vp929/Analysis/Shooting.lean`, `Posts.fare`, `.contract`,
  `.solve`; Git blob `9d2e8b5e467f8c0f2e25cd049586ef634a3d0220`.

`Certified` bounds the exact posted scalar correction by `D(x)` on

\[
 \frac{53}{100}y\le\operatorname{Re}b\le\frac74y,
 \qquad |\operatorname{Im}b|\le\frac{3y}{(1+\log y)^{30}},
 \qquad y=x+\mathrm{billX}.                            \tag{12}
\]

At an inner real point `54y/100<=b<=173y/100`, the disc of radius
`strip(y)=y/(1+log y)^30` stays inside (12) whenever
`strip(y)<=y/1000`, as in the donor `Capsule`. For any admitted
holomorphic activity family, Cauchy's formula gives

\[
 |\partial_b^n\Delta(b)|\le
 \frac{n!D(x)}{\mathrm{strip}(y)^n},\qquad
 \left|\Delta(b+s)-\sum_{j=0}^n
             \frac{\Delta^{(j)}(b)}{j!}s^j\right|
 \le D(x)\frac{(|s|/\mathrm{strip}(y))^{n+1}}
                    {1-|s|/\mathrm{strip}(y)}.         \tag{13}
\]

Here `|s|<strip(y)`; the complex derivative includes the chosen
holomorphic activity dependence. This is a Taylor expansion about a
positive `b`. The domain in (12) supplies no complex neighborhood of
`1/b=0`, and (13) supplies no Laurent remainder `K/b^3` at infinity.
The donor bound is
`D(x)=|2 phase_v(epoch x,budS(...,x))+2 rollFX(...,chiPrice(...,x))|`;
its proved `Chill_v` consequence is decay faster than each inverse
power of `log x`. Such a bound need not decay as any inverse power of
`x`. `prices_sum` instead proves the weighted bound

\[
 \sum_{j<i}\frac{D(\hat x_j)}{\mathrm{strip}(\hat x_{j+1})}
 \le\frac1{400}.                                      \tag{14}
\]

The resulting shooting map is a contraction with factor `1/4` in
the **ordinary supremum norm** on the finite coupling vector, not
a newly weighted source norm. Let `b` be its actual fixed point
and let `b^(3)` be a computed three-loop candidate in the same
admitted cylinder. Using the donor's own `updateBet`,

\[
 \max_i|b_i-b_i^{(3)}|
 \le\frac43\max_i
 \left|b_i^{(3)}-
       \mathrm{updateBet}(b^{(3)})_i\right|.           \tag{15}
\]

Proof: apply the triangle inequality and contraction to the
difference, obtaining `error<=error/4+defect`. The cylinder and
actual `Posts` hypotheses are essential. If the candidate's posted
step defects are bounded by `K/b_j^3`, (11) and (15) give the
explicit depth-independent error after matching their common
coarsest coupling. This is an actionable use of three loops once
the actual donor transfer and uniform remainder have been proved.

## 4. Scalar coupling freedom cannot erase the collar remainder

Use exactly the PR #334 notation
`a(U)=2-Tr U`, `price(U)=a(U)/2`, and

\[
 \log w(U)=\log w(1)-\kappa a(U)+r(a(U)),\qquad
 r(0)=r'(0)=0,\qquad b=\beta+2\kappa.                 \tag{16}
\]

The original normalized plaquette density is exactly
`exp[-b price(U)+r(a(U))]` on its original support. For any scalar
reference `b_ref`, equality of the density requires the complete
compensator

\[
 r(a(U))+(b_{\rm ref}-b)\operatorname{price}(U).       \tag{17}
\]

Along the SU(2) test `U(s)=exp(i s sigma_3)`, its second and fourth
derivatives at zero are, respectively,

\[
 b_{\rm ref}-b,
 \qquad 12r''(0)-(b_{\rm ref}-b).                     \tag{18}
\]

Their sum is the exact invariant `12r''(0)`, independent of every
reference-coupling choice. The six plaquettes affected by one
isolated link multiply both derivatives by six. On a scaled
direction of size `t`, the fourth derivative plus `t^2` times
the second derivative equals exactly `72r''(0)t^4`.
This finite calculation does not remove any other link or field
from the measure.

In particular a canonical remainder with zero quadratic jet forces
`b_ref=b`; its quartic jet is unchanged. The donor `Ionic` condition
removes the quadratic gauge coefficient on its prescribed affine
tests. The same conclusion follows on an affine Abelian curvature
test: its nonzero quadratic Wilson reading forces the original
coefficient in (16). A two- or three-loop scalar kinetic subtraction
does not pay the independent quartic collar jet.

The input audit in
[`gauge_remainder_input_class.md` at PR #334](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/16b0b3c51d608fb81ec1f837f7e1d2f076d66145/n1/research/overlap_adjoint_20261205/claude_donor_transfer/gauge_remainder_input_class.md)
requires `C_* (t/theta_0)^4<=delta_y`, with
`t=y^(-1/2) exp[(log log y)^2]` and
`delta_y=t/[1000 sqrt(y+billX)]`. Its stated sufficient threshold
is `y>=1.434*10^49`. Equation (12) also imposes
`y<=100b/53`; the reference budget cannot be increased independently
of the actual coefficient. Large finite thresholds can eventually
be reached on an ultraviolet trajectory; they do not forbid that
limit. They do not validate a prescribed lower-coupling step.

One can instead keep the exact quartic collar term
`r''(0)a(U)^2/2` in a richer reference action and retain the exact
opposite subtraction. The remaining one-link sixth derivative is
then `720r'''(0)`. This changes the reference action and requires its
own donor estimates; it is distinct from computing the two-loop
running of a Wilson coefficient. The original weight has zero
Taylor radius at the identity, so no convergent all-order link
series is inferred by repeating finite subtractions.

## 5. An explicit target for the thermal anisotropy calculation

Use PR #334's actual coefficient
`a(z,xi)=z_t(V)-z_s(V)` and its free slope `kappa`; this section's
`kappa` is the slope in N3 there, not the collar coefficient in
(16). The original note gives `kappa=1` at level zero. Suppose an
actual loop computation supplies a candidate `xi_3(b)` and a
complex disc of radius `2 epsilon/kappa` around it such that

\[
 |a(z(b),\xi_3(b))|\le\epsilon,\qquad
 \sup\big|\partial_\xi a(z(b),\xi)-\kappa\big|
                  \le\frac\kappa2,
 \qquad \kappa>0.                                    \tag{19}
\]

All other coupling, wave and activity arguments in the original
N3 box are retained; the bounds must hold uniformly over that
entire box. For an analytic tuning conclusion take any originally
admitted holomorphic family `z(b)`. The disc must lie inside the
previously proved admissible complex `xi` domain. The map
`xi -> xi-a(z(b),xi)/kappa` takes this closed
disc into itself and has contraction factor at most `1/2`.
Consequently the actual equation has one root in this disc, with

\[
 |\xi_*(b)-\xi_3(b)|\le\frac{2\epsilon}{\kappa}.       \tag{20}
\]

If the original coefficient and candidate are jointly holomorphic
in the coupling and `xi`, uniqueness and the nonzero derivative
give a holomorphic root wherever these uniform disc conditions
hold. For real data the root is real by conjugation and uniqueness.
Thus (19), with actual lattice finite parts and a complete uniform
remainder, supplies both the numerical enclosure needed by N3 and
the analytic dependence needed by N4. Its real enclosure must also
remain in the original interval `|xi-1|<=1/20`.

The isotropic continuum coefficients (1) determine neither
`z_t-z_s` nor the electric/magnetic gauge splitting. Those require
the original temporal boundary condition, complete block,
collar/Haar terms and full Majorana source output in the actual
coefficient calculation. Conditions (19) have not been established
for that output here.

## Verification and acceptance scope

`check_three_loop_step_and_collar.py` uses exact symbolic arithmetic
to verify the finite-step coefficients, inversion, scheme change,
primitive identities, discrete antiderivatives and collar jets.
It verifies algebra, not the uniform hypotheses (6), (19), or
donor `Certified` on this route. No C14 estimate is assumed and no
physical source hierarchy is replaced by a coupling polynomial.
The next score-bearing result is an actual full-output remainder
bound satisfying the unchanged C15 domain or C16 trajectory
criterion, with the remaining collar, symmetry, source and mass
conditions on that same construction. This note alone closes no gate.
