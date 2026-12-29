# Moving the current contact at several coincident equation rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E08.2 and E07.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

## 1. Why more than a one-row subtraction is needed

Use [Test](test.md). Write $F=Z_N\mathcal E_1$,
$A=Z_N\mathcal E_2$ and $B_i=Z_N b_i$,
in this note only. In particular $A$
is the **positive equation** in Rows,
so the current equation is $q_N A-F$.
The connection in a variation has its
own sign. Denote by $\eta$ the ordinary
physical sources, by $\rho$ the sources
of these eight types of rows, with
their spin components, and by
$\mathscr Z_N(\eta,\rho)$ the series of
the normalized products before measurement.
Use the source parities of Test, so all
polarized directions with their markers
are even. We do all calculations at fixed
finite degree with independent square-zero
parameters.

Write $S_N\rho$ for substitution on the
physical basis by
[Measured (1)](../overlap_adjoint_20261205/overlap_breaking_multiple_limits_dec28.md),
with the positive central derivatives.
If $\xi_N(f)$ inserts $J_N(\partial^c f)$,
the replacement directions are
$$
     S_N(F)=0,\quad S_N(A)=q_N^{-1}\xi_N,\quad
     S_N(B_i)=P_i+e_N^i q_N^{-1}\xi_N .                             \tag{1}
$$
Here $P_i$ includes its difference.
These are comparison directions. The
sources on the left in $\mathscr Z_N$
still insert the actual rows. By
[Agreement §1](agreement.md), the
physical limit of the series with its
measured coefficient is the measured
factor times $Z(\eta+S\rho)$, where
$Z$ denotes the physical series and
$S$ the limit of (1). This uses the
successive limits, in particular the
physical output for the final identity.

The older [WardLimits (1)](../overlap_adjoint_20261205/overlap_local_ward_limits_dec28.md)
uses $-\xi_N,0,P_i$. We give a local
change at the cutoff achieving this
second comparison in the limit. It
retains all the original raw singleton
rows at the cutoff, works simultaneously
at any fixed degree, and keeps both
equations in Rows (4) exact. In
particular it gives the second convention
for the force in [Force](force.md).
Just subtracting the flux contact with
the other **ordinary** fields misses
its contact with a second equation.

## 2. A finite substitution

Let $g=c_N\rho$ denote the sum of
the polarized test directions with
coefficients
$$
         c_N(F)=1,\qquad c_N(A)=q_N^{-1},
               \qquad c_N(B_i)=e_N^i/q_N .                         \tag{2}
$$
Define the proper contact vector
$X_{N,g}$ and number $b_{N,g}$ on
ordinary physical sources, linear in
$g$, as follows. Use the **first**
calculation of
[Marked §3](../overlap_adjoint_20261205/overlap_marked_action_dec29.md)
on every nonempty sublist, without
restricting marks. The field coordinate
$c_N(A',\beta)$ there is inserted in
the ordinary basis on the indicated
relative jet. This includes its
derivative directions. The number is
$\sigma_N(A',\beta)$ on that jet at
the root. Use one fixed choice of
complements and sufficient Taylor
orders on the required sublists, with
the actual primary incidents,
propagations and translations. Thus
the inputs are the contacts of
$V_J$ with its **positive** profile
derivative, including the common
current factor of that calculation.
They are calculated without a new
equation spectator. Their limiting
operators are $X_g,b_g$ of
[Null (4)–(7)](../overlap_adjoint_20261205/overlap_schedule_null_operators_dec26.md)
for this current. The odd singleton
number is zero. All matrix conversions
use the same physical representatives
as in (1).

Start with
$z_0=\eta+S_N\rho-\xi_N(g)$, $r_0=0$
and solve on $0\le s\le1$
$$
 \frac{dz_s}{ds}=\xi_N(g)-X_{N,g}(z_s),
       \qquad \frac{dr_s}{ds}=-b_{N,g}(z_s).                       \tag{3}
$$
All directions are combined before
this operation. There is no ordering
by type of row. In each homogeneous
degree the right side is known from
strictly lower degrees except for the
specified constant direction in degree
one. Indeed each contact contains a
factor of $g$ and at least one input.
Integrate polynomials in $s$ with
the given initial values. This gives
a finite recipe at every order.
The new physical product is
$$
   \boxed{\displaystyle
      \widetilde{\mathscr Z}_N(\eta,\rho)
           = e^{r_1}\mathscr Z_N(z_1-S_N\rho,\rho) .}              \tag{4}
$$
Use [Test (2)](test.md) on this
product with the **original** positions
for its incidences. This last convention
also specifies the order in every
number. An ordinary contact on two
labels in (3) sees the multipliers of
both of them, including their jets.
The prescription for current arguments
used to form a contact is the central
difference on the input. The physical
jet of the resulting field is taken on
the new test. No ordinary source in (3)
is an elementary measurement.

Here are four finite checks.

1. The degree-one part of $z_s$ is
   $\eta+S_N\rho+(s-1)\xi_N(g)$.
   Thus (4) has all the same singletons.
   Every correction has at least two
   inputs and uses a row. In degree two
   its field term uses the negative of
   the linear part of $X_{N,g}$ on
   $\eta+S_N\rho-\xi_N(g)/2$, and the
   number uses the same rule. For
   example on two $A$ roots the two
   ordered hits of one current on the
   other occur with coefficient
   $-1/(2q_N^2)$ each in this contact.
   They are not independent full
   subtractions.
2. All field terms are local changes
   in the original arguments, allowing
   the stipulated central shifts. Indeed
   each composition differentiates at
   one root and identifies the attached
   arguments there. A number applies
   its scalar functional only after
   these identifications. Nested shifts
   move the support by at most $C_L a$.
   Powers of $r_1$ place separate
   numbers on disjoint input sets. All
   operations restrict on deleting any
   parameter. The triangular map in
   (4) has an inverse by degree recursion
   (subtract its nonlinear part already
   computed at smaller degree, and undo
   the scalar at that input). Thus these
   are explicit additional contacts. To
   restore the original reading one
   undoes these on the open tests and
   uses Test (3)–(4).
3. If $\delta\rho$ is the direction
   $q_N A-F$ then $c_N\delta\rho=0$.
   In this direction $S_N\delta\rho$
   is $\xi_N$. With arbitrary other
   marked rows present, changing $\rho$
   in this direction and $\eta$ by
   $-S_N\delta\rho$ leaves (3) unchanged.
   Consequently the transformed
   insertion **minus its comparison**
   is exactly the original residual
   on the transformed product. No
   contact is moved from that residual.
   For the direction
   $\sum_i B_i-F+A$, again
   $c_N\delta\rho=0$ since
   $\sum e_N^i=q_N-1$. Here
   $S_N\delta\rho=r_N J_N^\sharp$
   on the derivative. The original
   residual is identically zero, hence
   so is the transformed one, even
   with other transformed insertions.
   The same calculation works on
   $B_i-e_N^i A$ with comparison $P_i$
   and its original bracket as residual.
   Polarization proves these identities
   with the masks and signs of Test.
4. For the comparison of an individual
   occurrence, subtracting
   $\xi_N(c_N\,\cdot\,)$ from (1)
   gives exactly $-\xi_N,0,P_i$.
   This is an equality of **directions**.
   The finite functional on those
   directions alone is not asserted
   equal to (4).

## 3. Estimates and the limiting identity

For (4) the discrete estimate of
[Measurements (2)](measurements.md)
holds with the unmeasured product
changed by exactly (4). Indeed on
each bounded box, the coefficients
in (1)–(2) and the field coordinates
in (3) are bounded at fixed sufficiently
large $d$. The scalar functionals are
bounded in a fixed finite test norm
there, by Marked §3 and Null (21).
All vector coefficients composed
through (3) are finite sums of
products of jets with constant
coordinates and the indicated shifts.
They have the weight bounds by
substitution in Null (6). For numbers
retain even the higher Taylor indices
of Marked at the cutoff. They have
the uniform finite-order estimate
and those above the weight tend to
zero. Only finitely many field
coordinates and input seminorms are
needed at any fixed degree. One can
choose the sublist orders starting
from the largest required final list,
enlarging the orders for its finitely
many earlier replacements. The
resulting maps on joint smooth inputs
are bounded into any required fixed
seminorm, allowing finitely many more
derivatives on the input.

To check the incidence detail, on a
field produced by (3), any required
measurement gap survives with half
its plateau at large $N$. If the
root lies inside the smaller plateau
then all evaluations defining its
coefficient in that band are zero,
including every derivative, by the
input masks. Numbers use the same
bounded estimates on every smooth
derivative in the remaining arguments.
Thus every active term has exactly
the support and smooth bounds used
in the proof of Measurements, with
the constants enlarged. This argument
uses the estimate on the active branch
itself, including the difference of
paired values or the centered Wick
combination when present. They have
the same test on their two sides.
The inactive comparison branches have
no incidence mask and use precisely
(4). This proves the claimed discrete
estimate without dividing by a mask
at its boundary. It also proves it
for [Clover (2)](clover.md).

After the signed summation use
[Agreement](agreement.md) on these
finitely many lists. All test changes
converge in the required seminorms
on bounded sufficiently smooth sets,
by Marked §3, the compactness argument
of [Bounds §2](../overlap_e12_physical_draw_actions_20261229/bounds.md)
for scalar functionals, and induction
in (3). First take the cutoff limit,
then the local period limit with the
common physical current. The physical
factor of the result is $e^{r_1}Z(z_1)$
with (3) now using limiting coefficients.
In this formula $g=c\rho$, where
$c$ is the limit of (2). In the
formal polarized algebra
$$
 \frac{d}{ds}\big(e^{r_s} Z(z_s)\big)
 =e^{r_s}
   \big(\partial_{\xi(g)}-\partial_{X_g}-b_g\big)Z(z_s)
 =0                                                               \tag{5}
$$
by Null (7) on **all** ordinary
arguments and all sublists. This is
coefficientwise polynomial
differentiation. Substituting $z_s$
is allowed even for repeated odd
inputs, since their separate parameters
precede the calculation. Evaluation
at zero gives
$$
     Z(\eta+S\rho-\xi(c\rho)).                                    \tag{6}
$$
Together with the measured factor
this proves the older comparison
simultaneously at every occurrence.
One may polarize (2) with independent
constant multiples, provided each
linear identity one wants to keep
still has $c_N\delta\rho=0$. No
commutation of distinct Ward vector
fields was needed.

Equation (5) is a physical identity.
It has not been applied to a fixed
conditional history that could itself
receive an equation contact. On such
a history the discrete comparison
still uses (4), including its numbers.
Nor does (6) claim that the two
assignments of a separate equation
to physical slots are identical. They
are related by the specified local
change of a common source.
