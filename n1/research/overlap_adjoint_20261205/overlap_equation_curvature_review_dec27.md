# Independent review of the curvature force comparison

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Curvature (1)–(13)](overlap_equation_curvature_dec27.md)
under the stated hypotheses**, working-tree blob
**0e836e7dd081b9be914b7d5d1250124e2c7264eb**.
I verified all 23 local pins against main
**3f68a075aa5dadeddbc50ca90ef3c5e46a4ee26c** and the new
[Window](overlap_equation_window_dec27.md) and
[Contacts](overlap_equation_contacts_dec27.md) blobs
**68bcb84064acff90227f226287d6f6ce0a05efb7** and
**6cedeb16068724934f00b64d74d5d7a1912d32c1**.
The November PDF has blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, antiperiodic spin on every axis, trivial imposed
center, zero angle, fixed collar, positive fermion exponent,
original orientation, all saturations and one vacuum denominator.

## Geometry and raw readings

On a fixed plane the degree-two term of the positive
plaquette logarithm and $-2\operatorname{tr}(T_iT_j)=\delta_{ij}$ give
$$
 -\operatorname{tr}((a^2 F_{\mu\nu}^iT_i)^2)
 =a^4 F_{\mu\nu}\cdot F_{\mu\nu}/2 .
$$
Summing unordered planes gives (1) with the two antisymmetric
variations equal. Invariance of the metric moves the adjoint
derivative with a minus sign. The negative derivative of the
action multiplied by $g^2$ therefore has the sign of (2).

In [Bare Ward (2)–(4)](ward20_current_and_defect.md) the
transpose of the forward curl incidence on the positive
$\nu$-link takes the face behind it minus the face ahead.
The negative derivative reverses this difference. Each link
of the adjacent pair gives $\partial_\mu B_{\mu\nu}$ on
the affine curl in that plane. The half sum keeps it once.
The four squares of either side have opposite center offsets
in pairs. After area division their average reads the root
value, so their centered difference gives the same derivative.
A constant curl gives zero, including against the constant
correction from projecting an affine slot test. At identity
the derivative of a transport multiplies a vanishing clover.
This leaves exactly $e_3$. By
[Support §4](overlap_regulator_support_dec27.md) the entire
force has multiplier
$1+2\kappa/(\beta_N-2\kappa)=\beta_N/(\beta_N-2\kappa)$.
At a zero the differentiated face stays weighted. The signs
in (3) agree with [Rows §1](overlap_complete_breaking_dec26.md).

I integrated each of the 60 coordinate monomials of a
four-component potential through degree two along unit edges
using exact rationals. The map to the constant and linear
curl coefficients had rank $26=6+24-4$. All 240 Bianchi
tests, 720 ordered Wilson incidences and 1,440 centered
clover differences passed, including both side lengths.
The trace check used the three Pauli matrices.

## Retained start and contact recursion

[Supercurrent, Lemma 2](overlap_supercurrent_separated_dec25.md)
excludes a constant lower reading in this charge. The field
multiplicity is three, with two more profile coordinates.
In [Fields (1)–(5)](overlap_fields_all_dimensions_dec25.md)
the linear closed form has potential $x^\rho B_{\rho\mu}/3$.
Its derivative against the constant gluino thus has the
physical factor $a_r^{-9/2}t_r h_r$ of
[Products (1)](overlap_schedule_products_dec26.md).
I kept both total and profile derivatives as in
[Short §1](overlap_schedule_short_distance_dec26.md).

The projection in §3 selects the third coordinate on the
whole output spinor and its reflection. The two stencils
intertwine the signed action there. An invariant complement
exists by finite group averaging. The change of lift therefore
has zero readings through the required weight. The enlarged
inspection includes the tiled faces of each side-two square.
Its product of four transported plaquettes has the good
bound by telescoping, and normalized derivatives by the
product rule. Apply the masks and the ordered letters of
[Birth §§1–2](overlap_division_birth_dec25.md) on the left
of the incoming ket, retaining every contraction.

Use separate bounds at $t-1$. Below it, division by
$\omega_l=M_{l,t-1}^{-1/20}$ in
[Columns (9)](overlap_schedule_columns_dec26.md)
changes $L^{-1}$ to $L^{-19/20}$ on the next level.
In the ordered product of inverses use the second inverse
on the left of the negative matrix difference and the first
on the right. The changed-step costs divided by $\omega_s$
sum to at most $1/(3^{1/20}-1)$.
The contact lift can stay fixed on nonsingletons because
Products (4) gives (5) for any inputs on the proper subsets.
Recompute those inputs, the projected forcing and every scalar.
One differenced part in Products (7) costs an extra $L^{1/20}$.
The downward multiplier is at most
$C_j L^{-1+\epsilon/2+1/20}\le1/4$.
The upward sum uses $\omega_i\le\omega_l$ for $i\le l$.

For the common scalar remainders the bound is
$M_{0,t-1}^{-1/20}/(1-3^{-17/20})$, and for the tail it is
$M_{0,t-1}^{-9/10}/(1-3^{-9/10})$, up to the stated constants.
Use the same microscopic scalar correction on complementary
sublists. [Limits (1)](overlap_schedule_limits_dec26.md)
then gives (4) before testing the output. At fixed $t,d$
the bounded stencil coefficients admit a further diagonal,
and the incoming ket with its lower history converges in
variation. The fixed indicators are Borel observations there.
Equation (4) removes this extra choice as $t$ increases.
The result identifies the renormalized local polynomial.

## Original derivative and current normalization

For (5)–(11) use the physical lift and ordered inverse of
[Equations §3](overlap_schedule_field_equations_dec26.md).
The coordinate change at $r$ is fixed. In mesh units a
profile derivative supplies $L^{-1}$ on the $7/2$ block,
so both blocks after the child sum have power $L^{-1/2}$.
The raw reading matrix on this total weight is the identity.
Equations (10) and the two raw readings above give (5).
Replacing the third column of the identity by $\mathsf w(G)$
has determinant $\mathsf w(G)_3$. Solving that system gives
(6), including the other four coefficients. The difference
is exactly $(c_3/\mathsf w(G)_3)(G-\mathcal D_N[\mathsf w(G)])$.
No identification of these vectors with the separately
chosen [Breaking](overlap_schedule_breaking_dec26.md)
columns enters the calculation.

With $c=a_r^4\mathcal L_{N,r}V$, Equations (7), (11) give
$M_{0,l}^{1/2+2\epsilon}M_{l,N}^{-1+2\epsilon}|V|$
in (8) up to a constant. Oddness removes the single scalar.
Breaking (17) and [Output (3)–(4)](overlap_variation_output_dec27.md)
apply to every incident sublist. The common graph estimate
uses the differentiated face and the polynomial costs of
[Graph §2](overlap_variation_graph_dec27.md).

In (9), $a_r^4\mathcal L_{N,r}V_N(G)=Z_N\mathsf w(G)$.
The forward product costs $C_\eta M_{0,N}^{-1/2+\eta}$
and $Z_N$ costs $C_\eta M_{0,N}^{1/2+\eta}$.
Thus (4) at the Window start costs at most the power
$-1/30+2/300=-2/75<-1/40$ in (11).
I checked the ordered inverse differences, this recovery of
the bare coefficients and the change of column on 40 exact
five-dimensional matrix products of lengths one through eight
in Python 3.13.2 and SymPy 1.14.0.

On subtracting the two raw stencils in (3) the completed
difference has incident part $C_N^P(Z_N b_i)$.
Adding (12) cancels precisely this part and leaves
Contacts (6). The same $-e_N^i/q_N$ multiplies the deletion
on the **whole** word and the gluino incident terms, giving
$e_N^i-(e_N^i/q_N)q_N=0$ on the gauge completion.
Contacts (10) applies to this signed combination. No limit
of $V_N(G)$ separately follows.

## Measured sources

At each fixed $t$ the first line of
[Sewing (2)](overlap_joint_schedule_sewing_dec26.md)
applies before the finite retained tests. Its second comparison
uses the uniform Haar integral bound of Sewing §4 times
(4) and (7) on the polynomial marginal. This yields (13).
Use the slow choice of [Joint §2](overlap_joint_schedule_limits_dec26.md)
for both test costs, then [Volume (3)–(4)](overlap_joint_schedule_volume_dec26.md).
The joint experiment starts its polynomial at the retained
level. The microscopic derivative occurs on the comparison
marginal. This gives no bound on direct multiplication by a
microscopic elementary row and uses a different choice of
$t$ from (11).

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
