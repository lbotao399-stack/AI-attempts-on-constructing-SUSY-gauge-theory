# Complete finite-coupling covariance on the curved stationary good domains

**24 November 2026. Author: GPT-6 Astra Pro, quartic agent.
Human operator: Li Botao. Task: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This applies the proved product-ball covariance theorem to the actual
curved stationary field and its compensated positive cuts. The compatible
coarse-field domain is intrinsic and has a strictly positive radius.
All holonomies, fine links, Pauli coordinates and Majorana coordinates
remain. The final compact rough-region bridge is a separate obligation.

## 1. Actual coarse domain and complete shifted coordinates

Use the exact stationary field and every curvature restriction in
[shifted_compact_coercivity.md](../curved/shifted_compact_coercivity.md),
including its equation (13):

\[
 \sup_{\bar p}\|1-\bar U_{\bar p}\|\le\delta,
 \quad
 \delta\le\min\left\{\delta_*,\frac1{1920BF},
 \frac1{3408\pi^2(112000000001152BF+144)}\right\}.
 \tag{1}
\]

The constants (B,F,\delta_*) retain the definitions in the original
curved stationary theorem. In particular the actual full stationary
solution obeys (\|u_*\|_\infty\le2BF\delta\le1/960).
Use the complete multiplicative coordinate

\[
 U_e=U_{*,e}\exp(i g\phi_e\cdot\sigma/2),\qquad
 |\phi_e|\le g^{-1/8},\qquad |m|\le1/2592.
 \tag{2}
\]

The exact Haar Jacobian in these coordinates is centered at zero. The
original kernel constant and action at the stationary field stay in the
unchanged numerator and denominator. They cancel only when the same
normalized expectation is formed.

The centered actual gauge action is exactly the compensated positive
sum constructed in the referenced proof. For every allowed cut and
interpolation, each atom has zero value and gradient at the origin,
and its full vacuum Hessian satisfies

\[
 \frac1{6816}\mathbf1\le H_*^{\rm cut}\le25\mathbf1.
 \tag{3}
\]

No gauge field being integrated is replaced by a field in a smaller
space. The cut is an auxiliary comparison on complete cells.

## 2. An explicit uniform analytic budget for the compensated atoms

Take component radius (1/1920) for the existing coordinate (v=g\phi).
At that radius the original positive comparison terms have the same
absolute coefficient budget less than 5000 per cell as on the vacuum
fiber. Every trace word has the same length and fixed unitary coarse
transports only conjugate its generators. Its full constant is zero.

There are exactly two added error atoms per fine plaquette: the shifted
relative plaquette and the curvature defect. The actual positive cut
construction subtracts their constants and linear terms separately.
For a Wilson trace word with at most four fine increments, its complete
absolute coefficient norm at twice this radius is less than twelve.
This follows from its scalar constant bounded by eight and its
nonconstant majorant (4(e^{6/960}-1)<4). The shifted difference
therefore has budget at most 24; the curvature expression, including
its original constant, has budget at most 32. Removing its scalar
constant and linear coefficients cannot increase either bound.

For one normalized kernel, the complete denominator calculation used
in the shifted proof applies with all independent coordinates: the
fixed shift has radius at most (1/960), and the new coordinate has
radius (1/1920). The combined exponential-word majorant lies within
the two-radius estimate of that proof. Each of the two complete kernel
potentials has coefficient norm less than one. Its linearly subtracted
error therefore has budget at most two. This uses the full coefficient
majorant; a scalar directional Taylor series is not substituted for
the multivariate sum.

Thus, before the compensating quadratics, a sufficient cell-anchored
budget is

\[
 5000+486(24+32)+4\cdot2=32224.
 \tag{4}
\]

Every such support lies within one cell neighborhood. Its rooted budget
is at most (81\cdot32224=2610144). The sum of all compensating
quadratic coefficients at each link is at most (1/(3408\pi^2)),
by equation (13) of the shifted proof. Both signs must be counted in
an absolute atom norm. Their additional rooted coefficient budget is
at most

\[
 \frac{2\cdot81\cdot244\cdot3}{3408\pi^2\cdot1920^2}<2.
\]

Consequently the conservative complete rooted bound

\[
 \boxed{10^7\quad\text{at component radius }1/1920}
 \tag{5}
\]

holds for every compensated cut and interpolation. It is a sum over
all scalar coefficients of the declared atoms, before cancellations.

Subtract their full quadratic polynomials. The same exact Taylor sum
used in the nonlinear cut proof,
\(\sum_{n\ge3}n(n-1)2^{-(n-3)}=28\), bounds the remaining
scalar-coordinate Hessian rows and columns by

\[
 28\cdot10^7\cdot1920^3\,g^{7/8}
\]

on (2). Choose the explicit nonempty coupling interval

\[
 \boxed{0<g\le1/81,\qquad
 28\cdot10^7\cdot1920^3g^{7/8}\le1/27264,
 \qquad g^2A_2\le1/27264,}
 \tag{6}
\]

and retain the original stationary theorem's coupling restrictions.
Here (A_2) is the complete fine-Pfaffian Hessian constant, as in the
flat product-ball covariance theorem. The middle inequality also puts
the full good domain inside half the coefficient radius in (5).

## 3. Full nonlinear Hessian and exponential conjugation

The exact normalized potential is the compensated gauge action divided
by (g^2), minus the full positive fine-Pfaffian logarithm, minus the
full logarithm of the product Haar Jacobian. The last term has positive
semidefinite Hessian. Equations (3), (5) and (6) therefore give

\[
 \Phi''\ge\left(\frac1{6816}-\frac1{27264}
                           -\frac1{27264}\right)\mathbf1
              =\frac1{13632}\mathbf1.
 \tag{7}
\]

The complete fine matrix is unchanged in its signed mass interval.
The real exponential derivatives about arbitrary unitary link centers
have the same Duhamel bounds as at identity. Its scalar Pfaffian Hessian
therefore has the same weighted row bound (48g^2A_2) at exponent
\(\lambda=(512\cdot2592)^{-1}\). Regional Dirichlet matrices obey
these same bounds by zero extension. No color-zero mean is used.

All gauge Hessian entries still have fine-anchor range at most twenty.
There are at most (59292<244^2) scalar coordinates in a row's
support. The vacuum norm bound 25 and the exact nonlinear remainder
therefore give absolute scalar row and column sums less than 6400.
The quadratic compensations have not enlarged their support.

Take

\[
 \boxed{c=1/13632,\qquad\alpha=1/13959168000.}
 \tag{8}
\]

Exactly as in equations (16)–(17) of
[weighted_good_covariance.md](weighted_good_covariance.md), the gauge
commutator costs (c/4), the fine-Pfaffian commutator costs at most
(c/4), and the on-site Haar term contributes zero. The whole
product-ball boundary condition commutes with each complete linkwise
scalar weight. Thus for every complete curved cut-good law,

\[
 \boxed{
 |\operatorname{Cov}(f,h)|\le27264
 \sum_{e,e'}e^{-\operatorname{dist}(e,e')/13959168000}
       \|\nabla_e f\|_{L^2}\|\nabla_{e'}h\|_{L^2}.}
 \tag{9}
\]

The domain (1), coupling interval (6), constants and boundary geometry
are all specified. The statement is uniform over finite volumes,
retained holonomies, curved coarse configurations in (1), and permitted
cut geometries. The observables themselves need no boundary condition.

## 4. Complete curved GOOD quartic and the remaining compact step

The all-compact fine inverse gives the same response bound

\[
 \|\partial_e D'(x,y)\|
 \le192\cdot2592^2e^{20\lambda}
       e^{-\lambda[\operatorname{dist}(x,e)+\operatorname{dist}(y,e)]}.
 \tag{10}
\]

Here the derivative is with respect to the complete multiplicative
logarithm at (U_*); its differentiated hopping still has two full
endpoints and norm at most four. The forest average stays constant.

For (0<\nu<\min(\lambda,\alpha)), use exactly the tree-rooted
four-linear norm and geometric sum from equation (20) of the companion
note. All three covariance pairings and all full gradient components
give

\[
 \boxed{
 \|\text{complete curved GOOD logarithmic quartic}\|_{\mathrm{rooted},\nu}
 \le245376\,g^2(192\cdot2592^2e^{20\lambda})^2
                  T_{\min(\lambda,\alpha)-\nu}^{5}.}
 \tag{11}
\]

This is the entire finite-coupling GOOD coefficient, including the
nonlinear fine-Pfaffian weighting. It has positive spatial exponent on
a positive intrinsic coarse-field domain. The fourth density coefficient
and subsequent physical retained-Pfaffian law retain the exact dictionary
already proved in the original quartic packet.

The exact full compact covariance still requires connected integration
of the rough-region insertions. Their marginal weights cannot be added
to (11) as a separation-independent error. Equations (9)–(11) supply
the uniformly checked curved good-domain estimates for that remaining
step; they do not identify its full answer with the GOOD restriction.
