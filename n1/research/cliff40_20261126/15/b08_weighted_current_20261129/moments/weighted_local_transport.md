# Exact local normalization and density-weighted Wilson transport

29 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/moment_control`.
Task `cliff40-15`, Issue 149, PR 166. Immutable scientific input:
`b9166c73bd3c4f1504f9ae9967b56086e67c199f`.

The retained positive transfer half-power changes the transport
question. This note proves a uniform bound for the actual
density-weighted local Wilson commutators and inserts the unchanged
complete current column into that bound. Its normalization is
`||T||_kin` times the original current norm. It is not a relative
quadratic-form bound by T and does not control a current column with
a thermal half-step removed.

The original kinetic presentation throughout is

\[
T=K^{1/2}vF_m^{\rm can}K^{1/2},\qquad
K=\prod_{e\ {m spatial}}K_e,\qquad
|m|\le\frac1{2592},\qquad \beta>0.
\tag{1}
\]

All norms of unmarked transfers are on the complete kinematic
gauge/Fock space, as in [1]. Every original representation,
canonical occupation, coherent order and spinor output is retained.

## 1. A local norm comparison with no power of beta

The inherited complete density estimate [1, equations (2)--(3)] is

\[
F_m^{\rm can}(U_e,U_{\ne e})
\le e^{6\pi/(1+m)}
F_m^{\rm can}(V_e,U_{\ne e})
\quad(U_e,V_e\in SU(2)).
\tag{2}
\]

It follows from the full Fock tangent bound `6/(1+m)` and the
original generator normalization `-i sigma_j/2`. The individual
center flip leaves the adjoint fermion density unchanged, so the
path length in (2) is at most pi. All other original links are fixed
only during this comparison.

We prove

\[
\boxed{
\left\|
\left(\prod_{b\ne e}K_b^{1/2}\right)
vF_m^{\rm can}
\left(\prod_{b\ne e}K_b^{1/2}\right)
\right\|
\le
\frac{6^{3/2}e^{6\pi/(1+m)}}{\lambda_0(\beta)}
\|T\|_{\rm kin},\qquad
\lambda_0(\beta)=\frac{2e^{-\beta}I_1(\beta)}\beta.
}
\tag{3}
\]

Here every product explicitly contains all original spatial bonds
other than the one displayed. The left side is the supremum of a
positive operator-valued multiplication function of that bond.
Choose a bond value U_0 and a norm-one complete spectator/Fock
vector f with quadratic form arbitrarily close to this supremum.
Freeze only the fermion density at U_0 inside the following scalar
integral, and let U_1 be a maximizer of that scalar integral:

\[
\int dU_{\ne e}\;v(U_e,U_{\ne e})
\left\langle
\left(\prod_{b\ne e}K_b^{1/2}\right)f,
F_m^{\rm can}(U_0,U_{\ne e})
\left(\prod_{b\ne e}K_b^{1/2}\right)f
\right\rangle.
\tag{4}
\]

The measure in (4) is positive because the full canonical density
is positive. This scalar integral is used to test the norm of the
original operator. It does not change the density in (1).

Exactly four spatial Wilson plaquettes contain e. Along any
geodesic from U_1 with class angle theta, the part of log v that
depends on e is a real linear combination of cos(theta) and
sin(theta). Its cosine coefficient is at most `4 beta`. At U_1 the
derivative of (4) in every tangent direction vanishes. Normalize
the positive integrand of (4) at U_1 to a scalar probability and
apply Jensen to its exponential. The mean sine coefficient is
zero by stationarity; the mean cosine coefficient is at most
`4 beta`. Therefore (4), at the geodesic endpoint, is at least
its value at U_1 times

\[
\exp[-4\beta(1-\cos\theta)].
\tag{5}
\]

This is an exact use of the four-staple Wilson action. It is not a
small-angle expansion. Since the maximum in (4) is at least its
value at U_0, (2) and (5) give a lower bound on the corresponding
unfrozen scalar integral: its value at the endpoint is at least
its value at U_0 times

\[
e^{-6\pi/(1+m)}e^{-4\beta(1-\cos\theta)}.
\tag{6}
\]

The original one-link Wilson kernel is
`K_e(U,V)=exp[-beta(1-tr_2(UV^{-1})/2)]`. Its diagonal is one.
Consequently its full positive square-root kernel section satisfies

\[
\|K_e^{1/2}(\cdot,U_1)\|_2^2=K_e(U_1,U_1)=1,
\qquad
K_e^{1/2}K_e^{1/2}(\cdot,U_1)=K_e(\cdot,U_1).
\tag{7}
\]

The section in (7) includes the whole positive Wilson character
series. It is square integrable by the first equality. Test T on
its tensor product with f. The squared kernel in that quadratic
form supplies `exp[-2 beta(1-cos(theta))]`. Multiplying by (6)
and integrating all of the tested bond gives

\[
\|T\|_{\rm kin}\ge
e^{-6\pi/(1+m)}\lambda_0(6\beta)
\left\langle f,
\left[
\left(\prod_{b\ne e}K_b^{1/2}\right)
vF_m^{\rm can}
\left(\prod_{b\ne e}K_b^{1/2}\right)
\right]_{U_e=U_0}f\right\rangle.
\tag{8}
\]

The normalized radial Haar integral, with the already used class
angle theta and then the integration variable `x=1-cos(theta)`, is

\[
\lambda_0(\beta)=\frac2\pi\int_0^2
e^{-\beta x}\sqrt{x(2-x)}\,dx.
\tag{9}
\]

Changing variable from x to x/6 in the integral at `6 beta` gives

\[
\begin{aligned}
\lambda_0(6\beta)
&=6^{-3/2}\frac2\pi\int_0^{12}
e^{-\beta x}\sqrt{x(2-x/6)}\,dx\\
&\ge6^{-3/2}\frac2\pi\int_0^2
e^{-\beta x}\sqrt{x(2-x)}\,dx
=6^{-3/2}\lambda_0(\beta).
\end{aligned}
\tag{10}
\]

The integrands compared in (10) are nonnegative. Taking the
supremum in (8) proves (3). Congruence by the omitted kinetic
factor also gives the exact full operator inequality

\[
\boxed{
\frac{T}{\|T\|_{\rm kin}}
\le6^{3/2}e^{6\pi/(1+m)}
\left(\frac{K_e}{\lambda_0(\beta)}\otimes I\right).
}
\tag{11}
\]

This improves the beta-dependent local envelope in [1, equation
(7)]. It does not identify the kinematic and physical top
eigenvalues.

The proof remains valid when other specified kinetic factors have
already been omitted: treat their original link coordinates as
parameters, apply (8) at each such value, and take their supremum.
Thus omitting any four original factors costs at most
`6^6 exp[24 pi/(1+m)] lambda_0(beta)^(-4)`, and omitting any eight
costs at most `6^12 exp[48 pi/(1+m)] lambda_0(beta)^(-8)`.
These are statements about the full density on all original links.

## 2. The positive Wilson kernel controls the square-root commutator

The full radial probability proportional to the integrand of (9)
satisfies

\[
\begin{aligned}
\beta
\frac{\displaystyle\int_0^2
x e^{-\beta x}\sqrt{x(2-x)}\,dx}
{\displaystyle\int_0^2e^{-\beta x}\sqrt{x(2-x)}\,dx}
&=\frac32-\frac12
\frac{\displaystyle\int_0^2
\frac{x}{2-x}e^{-\beta x}\sqrt{x(2-x)}\,dx}
{\displaystyle\int_0^2e^{-\beta x}\sqrt{x(2-x)}\,dx}\\
&\le\frac32.
\end{aligned}
\tag{12}
\]

Integrate the derivative of
`x^(3/2)(2-x)^(1/2) exp(-beta x)` to obtain the equality;
its boundary values vanish and its derivative is integrable.
Since the fundamental matrix difference obeys
`||U-V||^2=2(1-tr_2(UV^{-1})/2)`, Cauchy--Schwarz and the
operator-valued Schur bound for the positive kernel give

\[
\|[K_e,U_e]\|
\le\lambda_0(\beta)\sqrt{3/\beta}.
\tag{13}
\]

The same estimate holds for the opposite orientation.
For positive bounded operators, the square-root map obeys
`||A^(1/2)-B^(1/2)||^2<=||A-B||`: if the right-side norm is a
nonnegative scalar, each operator is bounded by the other plus
that scalar times I; square-root monotonicity and the scalar
inequality `sqrt(s+r)<=sqrt(s)+sqrt(r)` prove the two signs.
Apply this fact to K_e and its unitary conjugate by U_e. Then

\[
\|[K_e^{1/2},U_e]\|^2
\le\lambda_0(\beta)\sqrt{3/\beta}.
\tag{14}
\]

This argument uses positivity of the original Wilson kernel in
(13) and operator positivity of K_e in (14). It assumes no sign
for the pointwise kernel of its square root.

Combining (3) and (14) proves

\[
\boxed{
\|(vF_m^{\rm can})^{1/2}[K^{1/2},U_e]\|^2
\le6^{3/2}e^{6\pi/(1+m)}\sqrt{3/\beta}\,
\|T\|_{\rm kin}.
}
\tag{15}
\]

The omitted-factor identity is exact: the commutator factors as
the product of every spectator kinetic half-power and the
one-link commutator. The intermediate fundamental index is
retained with its full two-dimensional norm.

For an ordered product of four fundamental link matrices, the
telescoping difference of its values at two configurations is
bounded by the sum of the four fundamental differences. Its
Schur bound is therefore four times that in (13), with the norm
of the product convolution in place of lambda_0. Square-root
monotonicity applies because the complete ordered product is
unitary. Apply the four-factor version of (3). For every original
oriented elementary plaquette p,

\[
\boxed{
\|(vF_m^{\rm can})^{1/2}[K^{1/2},U_p^{\pm1}]\|^2
\le4\,6^6e^{24\pi/(1+m)}\sqrt{3/\beta}\,
\|T\|_{\rm kin}.
}
\tag{16}
\]

The same argument for the exact ordered product of two original
plaquette matrices, in either orientation, has eight matrix
factors and at most eight different bonds. Repeated bonds are
counted in the telescoping difference and only once when omitting
kinetic factors. Since the constant in (3) exceeds one,

\[
\boxed{
\|(vF_m^{\rm can})^{1/2}
[K^{1/2},U_p^{\pm1}U_q^{\pm1}]\|^2
\le8\,6^{12}e^{48\pi/(1+m)}\sqrt{3/\beta}\,
\|T\|_{\rm kin}.
}
\tag{17}
\]

All signs in (16)--(17) are independent orientation choices.
No restriction on any spectator gauge or fermion variable occurs.

## 3. The actual four-leaf clover scalar coefficient

Retain the full original clover

\[
F_{ij}(x)=\frac18\sum_{p\in{\rm clover}_{ij}(x)}
(U_p-U_p^{-1}).
\tag{18}
\]

Its square contains 64 ordered products with coefficient modulus
`1/64`; each is covered by (17). The fundamental trace has
operator norm at most two as a map on auxiliary matrix operators.
Triangle inequality, before taking the squared norm, therefore
gives

\[
\boxed{
\|(vF_m^{\rm can})^{1/2}
[K^{1/2},\operatorname{tr}_2 F_{ij}(x)^2]\|^2
\le32\,6^{12}e^{48\pi/(1+m)}\sqrt{3/\beta}\,
\|T\|_{\rm kin}.
}
\tag{19}
\]

This scalar multiplication operator acts on every original Fock
occupation. The complete annihilation-family CAR contact in [2]
contains its summed scalar coefficient
`4 sum_(x,i<j) tr_2 F_ij(x)^2` together with its quadratic
canonical-fermion part. Equation (19) bounds that exact scalar
coefficient; it does not equate it to the full contact.

There are exactly `3N^3` terms in the spatial and plane sum.
Consequently the intensive original scalar coefficient satisfies

\[
\boxed{
\left\|(vF_m^{\rm can})^{1/2}
\left[K^{1/2},\frac4{N^3}
\sum_x\sum_{i<j}\operatorname{tr}_2 F_{ij}(x)^2\right]
\right\|^2
\le4608\,6^{12}e^{48\pi/(1+m)}\sqrt{3/\beta}\,
\|T\|_{\rm kin}.
}
\tag{20}
\]

The normalization in (20) is displayed rather than absorbed in a
new source. The bound for the original unnormalized coefficient
is its right side multiplied by `N^6`.

## 4. Exact insertion of the complete current column

On the full common polynomial core, for any one of the original
bosonic multipliers above, its weighted commutator norm equals
the norm of its complete kinetic transport with the left
`T^(1/2)` retained, as in [2, equation (7)]. Equation (15) therefore
gives, without changing the actual current column [1, equation
(15)],

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|
T^{1/2}(K^{-1/2}U_eK^{1/2}-U_e)
\left[T^{(t-4)/2}(TT_{\chi_a}T)
T^{(N-t-4)/2}\otimes I_2\right]
\right\|_2^2}
{2\|T\|_{\rm kin}N^3Z_Nc_2(t)}\\
&\hspace{15mm}\le
6^{3/2}e^{6\pi/(1+m)}\sqrt{3/\beta},
\qquad \beta\ge4,\quad t=N/3,\quad3\mid N,\quad N\ge36.
\end{aligned}}
\tag{21}
\]

The local operator estimates above hold for every beta greater
than zero. The actual-current supplier is used here on its stated
domain `beta>=4`. The tensor identity contributes exactly the
displayed factor two.
The weighted operator first extends boundedly by (15); its action
on the full Hilbert--Schmidt column is then defined by continuity.
No inverse is applied outside its common-core or closed-composition
domain. The same operation, with the full clover scalar multiplier
of (20) written out, gives

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|T^{1/2}
\left[
K^{-1/2}\left(\frac4{N^3}\sum_x\sum_{i<j}
\operatorname{tr}_2 F_{ij}(x)^2\right)K^{1/2}
-\frac4{N^3}\sum_x\sum_{i<j}
\operatorname{tr}_2 F_{ij}(x)^2
\right]
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2}
{\|T\|_{\rm kin}N^3Z_Nc_2(t)}\\
&\hspace{15mm}\le
4608\,6^{12}e^{48\pi/(1+m)}\sqrt{3/\beta}.
\end{aligned}}
\tag{22}
\]

On the unchanged prescribed family `beta=4 log N`, the right
sides of (21)--(22) are respectively

\[
\frac{\sqrt3\,6^{3/2}e^{6\pi/(1+m)}}{2\sqrt{\log N}},
\qquad
\frac{2304\sqrt3\,6^{12}e^{48\pi/(1+m)}}{\sqrt{\log N}}.
\tag{23}
\]

Both tend to zero uniformly on the original signed mass interval,
since `1/(1+m)<=2592/2591`. Their constants are explicit and
large. No finite-prefix smallness is claimed.

## 5. Exact remaining boundary

The denominator in (21)--(22) is `||T||_kin` times the unchanged
complete-current norm. Equations (15)--(22) do not replace this
denominator by a T-weighted quadratic form. If a Ward readout
requires a current column with a half-step removed, the corresponding
same-current thermal ratio must remain. These bounds also do not
establish a higher bare kinetic moment of the complete current.

The quadratic fermion part of the complete spatially summed
canonical-row contact, the six ordered corrections of [2], and
the full differentiated electric/centered-score source must be
combined at their actual thermal placements. The scalar estimate
(22) alone supplies neither a physical endpoint sign nor an
admissible tuned mass. The requested scaled Ward-mass limit and
score increment are unproved here.

The historical local-gauge-marginal theorem [4] provides a
positive comparison law with additive errors on a one-sided
mass interval. Its absolute-source estimates do not supply the
normalized complete-current conditional law needed to divide
those errors by `N^3Z_Nc_2(t)`. The exact proof above does not use
that comparison law or its finite-degree truncation.

## Sources and verification

The immutable Git blobs and local content hashes are recorded in
`source_registry.json`. Sources [1]--[3] were fetched at the
scientific input commit. Source [4] is the historical commit
explicitly cited by the original mass-condition document; its path
is absent at the current scientific input and it is used only for
the scope comparison in Section 5.

1. `b08_complete_current_energy_20261128/current/local_haar_current_transport.md`:
   complete one-link density tangent, generator normalization,
   exact Wilson kernel, full kinematic convention, and actual
   complete-current Hilbert--Schmidt norm.
2. `b08_current_transport_20261129/electric/weighted_canonical_row_transport.md`:
   six exact corrections, retained density-weighted half-power,
   complete four-leaf normalization and scalar CAR coefficient.
3. `b08_current_transport_20261129/electric/symmetric_electric_density_remainder.md`:
   independently recorded full density tangent and unresolved
   differentiated-current normalization.
4. `n1/research/wilson_local_gauge_marginal/README.md` at
   `ecf4bf18270a3bc73b8352c063baa08c694e0895`:
   finite-degree source comparison and its one-sided domain.

The infinite representation statement is proved by the positive
kernel, full Fock density and operator arguments above. Finite
checks can verify the exact constants and polynomial counting;
they do not evaluate an interacting N=36 integral or replace this
analytic proof.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/moment_control`.
