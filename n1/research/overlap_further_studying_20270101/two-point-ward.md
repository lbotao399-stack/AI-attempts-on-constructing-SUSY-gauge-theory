# Local removal of all two-point numerical supercurrent and stress divergences

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. This concerns the
[threshold audit §§2–5](../actual_E15_E16_threshold_dependency_audit_20261231/README.md).
Use the hypotheses on the selected massless AP fields, their
algebra, completed products and local contacts through the orders
indicated below. These include zero energy, the original physical
normalization and the analytic inputs to those results. We do
**not** assume a gap, analyticity at zero momentum, a nonzero
condensate or the connected Taylor prescription.

**Theorem.** There is one purely numerical, local product change,
with zero singleton part, for which the divergences of both
supercurrents and the symmetric stress have no numerical contact
with **one arbitrary polynomial field of any dimension**. This
includes all current-current, current-stress and stress-stress
entries, with both orders of divergence imposed simultaneously.
The coefficients are obtained from the contact polynomials,
except for an optional rotational averaging of the two-stress
function that can instead be done by a finite tensor solve.
No numerical contact of higher arity is asserted to vanish.
The identities are beside all separated exterior words.

For the earlier solution of the polynomial equations see
[the December 31 calculation §§6–12](../actual_E09_E11_E13_source_confluence_20261231/gap-free-polynomial-contact-systems-and-actual-plateau-obstruction.md).
This is a second derivation with explicit inverses and
finite matrix tests.

## 1. Coordinates and the actual scalar polynomials

Use independent centered source columns and the profile
derivative rule of [Contacts §1](../overlap_adjoint_20261205/overlap_full_action_contacts_dec26.md).
At a fixed finite cut complete all components of $J,\bar J$
and a symmetric representative of $\Theta$ to linear coordinates.
Here the independent polynomials are taken before imposing field
equations in products. We justify this choice below. Momentum
polynomials are on the two-position conservation plane. Use
$z_\mu=\mathrm i p_\mu$ for the symbol on the first test and
$-z_\mu$ on the second.

Let $C_{A,B}$ denote the centered two-point distribution in
the chosen prescription. The coefficient of a numerical
two-point change is a polynomial $U_{A,B}(z)$ of degree
$\le\Delta_A+\Delta_B-4$, with
\[
             U_{A,B}(z)=(-1)^{|A||B|}U_{B,A}(-z).
\]
Subtract $U$. For the first insertion a vector-spinor current,
the equation to solve is
\[
              z_\mu U_{J_{\mu a},B}=b_{a;B}(z),                    \tag{1}
\]
and similarly for the barred current. For the stress it is
\[
              z_\mu U_{\Theta_{\mu\nu},B}=b_{\nu;B}(z).             \tag{2}
\]
In these equations $b$ is exactly the corresponding contraction
of $C$. Indeed the field output with one spectator is a centered
singleton. Its vacuum expectation vanishes, and the divergence
has zero expectation with no spectator. The remaining term is
supported on the diagonal by Contacts, including for an
independent null spectator. Its polynomial has degree at most
$\Delta_B+1/2$ or $\Delta_B+1$ respectively. These are precisely
the restrictions to one spectator of the actual contact
coefficient, measurable by [Stress jets §2](../overlap_adjoint_20261205/overlap_joint_stress_jets_dec27.md)
and the analogous normal tests in Contacts. Removing the
vacuum coefficient removes that scalar beside *every* exterior,
because the field terms on the right are unchanged at this
arity. A derivative declared on a slot is always taken before
restriction, also on $U$.

The currents have eight independent vector-spinor components
in each chirality. In [Algebra, Theorems 2–3](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md)
the higher-spin piece is nonzero by its free limit and the
spinor piece is the nonzero multiple of the spinor descendant
in (17)–(18). They are inequivalent irreducible pieces.
There is no dimension-$7/2$ null. The charges of the two
families are distinct. We use the common-field identification
of [Pair, Theorems 1–2](../overlap_adjoint_20261205/overlap_schedule_pair_contact_dec27.md)
and [Axial anomaly, Theorem 4](../overlap_adjoint_20261205/overlap_schedule_axial_anomaly_dec27.md).

Here is also a check on the ten stress components at the
undifferentiated top. In the separated quotient the possible
neutral lower or differentiated directions through four are
the vector $R$ and its first derivatives. The span they
generate is rotation invariant. On the traceless symmetric
irreducible representation a dependence would place the whole
traceless stress there. The only intertwiner into that span is
a multiple of the traceless symmetrized derivative of $R$.
This contradicts the free limits in Algebra Theorem 2, where
the traceless stress contains a nonzero gauge part independent
of derivatives of the fermion bilinear. For the trace the
only possibility would be a multiple of $\partial\cdot R$.
In that event the two nonzero fields $\mathsf X,\bar{\mathsf X}$
in (18) there would both be nonzero multiples of
$\partial\cdot R$. All four supercharges would then annihilate
this divergence. By the mixed algebra all four ordinary
derivatives of it would vanish at separation. This is
impossible. For fixed exterior point insertions its separated
value would be constant in the remaining point, by connectedness
of the complement of a finite set in four dimensions. The
constant for a divergence is zero. Smear the point against a
unit bump dilated by $L$ in an annulus away from the exterior.
Integration by parts gives $O(1/L)$ by the translated local
bounds for $R$, using a bounded partition into unit boxes.
Equivalently use just the reflected two-point function with
that divergence and its adjoint, with the second argument
smooth in a fixed ball. The constant vanishes on its exterior
by the same bound. The reflected state is zero, and the
separated field is null by locality and cyclicity on the
physical field quotient. This contradicts (9) of Axial anomaly.
Thus no combination of the components is lower or a declared
derivative. Their independent top projections can be used as
coordinates, adding lower derivatives by a triangular change.
All arguments here use the actual anomalous multiplet. Replacing
it by the free one would lose rank.

## 2. One distinguished leg

If the second position is outside the current and stress
coordinates, impose just one of (1) and (2). The constant
part of $b$ vanishes by the enclosing plateau with vacuum
exterior, [Outer (4)](../overlap_adjoint_20261205/overlap_full_action_outer_dec26.md).
In (2) the linear part $b_\nu=B_{\mu\nu}z_\mu$ satisfies
$B_{\mu\nu}=B_{\nu\mu}$. Indeed use $x_\rho$ times the
plateau and antisymmetrize with $\nu$ as in Stress jets (5).
The orbital term has zero centered singleton expectation.
The enclosing angular flux of a single centered field has
zero expectation by [Angular (1)](../overlap_adjoint_20261205/overlap_full_action_angular_dec26.md).
For a null singleton use its vanishing at separation, since
the flux is outside. For total derivatives differentiate the
same singleton statement. This proves the assertion for
the full list, also before the quotient.

For each homogeneous part of degree $r\ge1$ of (1) take
$U_{\mu a;B}=\partial_{z_\mu} b_{a;B}/r$. For degree one
of (2) take $B_{\mu\nu}$. At degree $r\ge2$ of (2) set
\[
 U_{\mu\nu;B}
 =\frac{\partial_\mu b_\nu+\partial_\nu b_\mu}{r-1}
      -\frac{\partial_\mu\partial_\nu(z\cdot b)}{r(r-1)} .           \tag{3}
\]
Here derivatives are in $z$. Contracting the numerator of
the first part with $z_\mu$ gives $(r-1)b_\nu+
\partial_\nu(z\cdot b)$. Euler's identity on the second
part cancels the derivative. These formulas have exactly
degree $r-1$.

## 3. Two current positions

Mixed current-stress readings are zero by parity. For two odd
currents suppress their spectator spinor indices. Write
\[
       z_\mu C_{\mu\nu}=b_\nu,\qquad
       z_\nu C_{\mu\nu}=c_\mu .
\]
The second polynomial is defined with the **positive** $z$
contraction, hence includes the sign change from the divergence
on the second test. It is also obtained from the exchanged
first-position reading by graded exchange. Commuting the two
multipliers gives $z\cdot b=z\cdot c$ identically. By charge
only opposite chiralities can occur. Consider the parity
under inversion of all four coordinates. The two
vector signs cancel and the two spinor signs are opposite,
so the **two-current tensor at fixed components is odd**
under $z\mapsto-z$. Thus the divergence polynomial is even.
Equivalently the combined inversion and charge character of
the numerical divergence is $\mathrm i^{2(7/2+1/2)}=1$.
Only degrees two and four remain after the plateau.

For any homogeneous degree $r\ge2$ let
\[
       U^0_{\mu\nu}=\partial_\mu b_\nu/r,\qquad
       h_\mu=c_\mu-z_\nu U^0_{\mu\nu},\qquad
       A_{\rho\mu}=\frac{\partial_\rho h_\mu-
                                  \partial_\mu h_\rho}{r+1}.
\]
Then $z\cdot h=0$ and $z_\rho A_{\rho\mu}=h_\mu$ by
Euler's identity. Both divergences are solved by
\[
        U_{\mu\nu}=U^0_{\mu\nu}
                    +\frac{z_\rho\partial_\nu A_{\rho\mu}}{r-1}.    \tag{4}
\]
The first contraction kills the added term by antisymmetry.
The second gives $h_\mu$ by homogeneity of $A$. Use graded
exchange to define the other order. In particular the
division by $r-1$ never uses a missing degree-one compatibility
condition.

## 4. Two stresses

For the existence proof average the two-point distribution
over proper rotations of its argument and tensor indices.
Off the diagonal the distribution is covariant by the
physical stress transformation law. The difference from the
average is therefore a contact polynomial $P$ with pair
exchange symmetry. Its contribution to $U$ can be taken to
be $P$ through degree four. Indeed divergence commutes with
rotation of the tensors, and the actual divergence polynomial
and its average have degree at most five. Every higher
homogeneous piece of $P$ thus has zero divergence in both
positions. This argument uses compact averaging of a
distribution, with no Fourier regularity at the origin.

For the averaged divergence, covariance and symmetry in the
last two indices give the three tensor types
\[
   z_\nu\delta_{\rho\sigma},\qquad
   z_\rho\delta_{\nu\sigma}+z_\sigma\delta_{\nu\rho},\qquad
   z_\nu z_\rho z_\sigma ,
\]
times polynomials in $z^2$. To verify this, take a real
coordinate direction for $z$ and use its $SO(3)$ stabilizer.
The possible components are the longitudinal triple, the
longitudinal first with a transverse trace, and the two
symmetric placements of the transverse pair involving
the first index. The alternating tensor is killed by the
symmetric pair. At degree one a rank-four invariant has
only the two indicated metric pairings after symmetrization.
Indeed sign flips in pairs require all multiplicities even
or all odd. With four different indices the alternating
possibility is excluded. For even multiplicities a rotation
by $\pi/4$ in a coordinate plane makes the all-equal
entry the sum of the three paired entries. At odd degrees
three and above the displayed types already span the
three allowed components at a unit vector. Inversion
excludes even degrees.

Preimages under (2), in the displayed order, are
\[
 \delta_{\mu\nu}\delta_{\rho\sigma},\qquad
 \delta_{\mu\rho}\delta_{\nu\sigma}+\delta_{\mu\sigma}\delta_{\nu\rho},
 \qquad
 \delta_{\mu\nu}z_\rho z_\sigma+
 z_\mu z_\nu\delta_{\rho\sigma}-z^2\delta_{\mu\nu}\delta_{\rho\sigma}.
                                                                    \tag{5}
\]
All are symmetric within and between the pairs. Hence the
second divergence is also correct. This proves solvability
from the actual tensor distribution. To compute the answer
directly from $b$, solve (2) on exchange-symmetric polynomials
through degree four by finite elimination. The proof above
shows this system is consistent, without measuring $P$.

## 5. One change

Set undetermined pairs of ordinary spectators to zero in
the adapted basis, transform back, and average the answer
over the finite signed symmetries, charge and antilinear
reflection with the actual label transformations. This
preserves the equations by equivariance. The result is a
single local numerical quadratic functional $u_2$ with
the stated degree bounds. Multiplication by $\exp(-u_2)$
on the original source functional preserves the singleton
data, the exterior factorization and the reflected triangular
equivalence by the partition argument of
[Subtraction §2](../overlap_adjoint_20261205/overlap_gap_ward_subtraction_dec27.md).
Only that algebraic argument is used. For each new spectator
choose its column once, using a nested basis. Equations
(1)–(4) require no coefficients with two unrestricted
spectators, so the construction works on the union of
finite cuts.

The proof normalizes the actual numerical Ward terms up to
one spectator. Prescribing these **particular** transverse
parts in advance in a larger system could obstruct a solution
at higher orders. They have not been imposed in the all-arity
problem.

## 6. A second proof on the actual lattice symmetries

One can even omit continuous rotational covariance of the
separated stress in §4. The needed symmetry of the completed
two-stress tensor is then just that of the proper signed axes.
This smaller calculation also tests the distinction between
two separately solvable equations and one common subtraction.

In fixed odd degree $r$ use the maps
\[
 \begin{aligned}
    L(U)_{\nu,\rho\sigma}&=z_\mu U_{\mu\nu,\rho\sigma},\\
    K(b)_{\nu\sigma}&=z_\rho
                    (b_{\nu,\rho\sigma}-b_{\sigma,\rho\nu}).
 \end{aligned}
\]
Take the invariants of the proper signed permutation group.
For $U$ use unordered pairs of symmetric pairs and monomials
of degree $r-1$. For $b$ use a distinguished vector index,
a symmetric pair and monomials of degree $r$. Then
$K L=0$. The actual two-stress $b$ satisfies $K b=0$ as
well. Indeed the odd part of its parent distribution under
momentum reversal vanishes by inversion. Pair exchange
therefore exchanges the two symmetric tensor slots at fixed
momentum. Multiplication by both momenta commutes in that
distribution, which gives the asserted polynomial identity.

Exact dimensions and ranks are as follows.

| $r$ | $\dim U$ | $\dim b$ | rank $K$ | rank $L$ |
|---:|---:|---:|---:|---:|
| 1 | 3 | 3 | 0 | 3 |
| 3 | 9 | 10 | 2 | 8 |
| 5 | 28 | 26 | 4 | 22 |

Here is a reproducible finite proof of the table. Count every
axis among tensor indices and monomial factors together.
Invariance under flipping two axes requires all four counts
to have the same parity. On the even part sum the permuted
basis element over all 24 permutations. On the odd part
weight each permutation by its sign, the sign of the flips
required to give determinant one. Omit a zero sum and take
only the lexicographically least representative in each
orbit. These give a basis by disjoint supports and averaging.
For each repeated pair write each distinct order once, put
the contracted index in the sorted monomial and sum the
result, antisymmetrizing the free indices for $K$. Eliminate
the largest remaining coordinate in each column against
earlier pivots using rational arithmetic.
[test_np_stress_axes.py](test_np_stress_axes.py) implements
these operations and checks the image, composition and ranks.
Thus $\ker K=\operatorname{im}L$ on the actual bound in
every degree. Equations (2) can be solved without the angular
average in §4.

[ward_pairs.py](ward_pairs.py) includes the two-current and
single-leg formulas and a solver for the full two-stress
matrix. [test_np_ward_pairs.py](test_np_ward_pairs.py) checks
the latter on all 2530 columns, without restricting that
test to invariant tensors. The full ranks in degrees one,
three and five are 55, 540 and 1736. These tests verify the
linear maps. No free current is substituted for an interacting
value of $b$.
