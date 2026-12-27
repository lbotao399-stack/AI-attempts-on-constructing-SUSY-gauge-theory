# The physical supercurrent in the common hierarchy of arbitrary local fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09 and E11, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **a8f4b4412fdca3f43097c42baced9ec4b06f1275**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Proposition 118.6 and Lemma 118.7 on
pp. 954–955 for the order of insertions and
support. The proof is conditional on the
following adjoint bounds and their hypotheses.
The proof of Conservation includes a review
and the particular use of [Breaking on the schedule](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/679242063053782c7e02122ea8deba68e1107ee6/n1/research/overlap_adjoint_20261205/overlap_schedule_breaking_dec26.md)
by Claude Opus 5.6 in [PR 947](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/947),
proof blob **0992360b2935d173f30409d694a615f25f76e188**.

* [Common (1)–(3)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Matching (1)–(7)](overlap_current_comparison_matching_dec26.md)
  **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**.
* [Contacts (1)–(5) and §4](overlap_current_comparison_contacts_dec26.md)
  **4672fd94a4703353106bbe6690ebfc8e80f1a6c3**.
* [Conservation (2)–(4), (9)–(10)](overlap_physical_current_breaking_dec26.md)
  **477bdb1d3696b666bd5bb1da8248c4c04b4c15c4**.
* [Products (1)–(5)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Derivatives (8)](overlap_schedule_derivatives_dec26.md)
  **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**.
* [Joint (1)](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume (1)–(3)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Original inverse (6)–(7)](overlap_division_inverse_dec24.md)
  **f12ef0115a40495304f9fa842698258455c299b8**.
* [Original current (7), (14)–(18)](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Distances (2), (21), (22)](overlap_short_distance_dec25.md)
  **d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**.
* [Phase §§4–5](overlap_current_phase_dec25.md)
  **74ff4c73469dbef9ecc1b11e5e54a8da1c763000**.
* [Action (1), (18)–(24) and Corollary 2](overlap_supercharge_action_dec25.md)
  **407b0cef3ceed85256150d3a01715276e270ec4a**.
* [Charges (6)–(8) and Theorem 2](overlap_physical_charges_dec25.md)
  **3748d6370edb846beba2f360eb611057151418b2**.
* [All currents Theorem 1 and Corollaries 3–4](overlap_conserved_currents_dec26.md)
  **615d342cca4de3ea3dff06cbdcb0570065708cfa**.

## 1. Which current is conserved

Use the massless four-axis antiperiodic
SU(2) adjoint overlap of Common, with periodic
links and trivial center background. Use the
fixed physical trajectory and the same selected
cutoffs and periods as in Conservation. The
superscripts $1,2$ denote the fixed-order
and increasing-schedule prescriptions of
Matching. The first uses the minimal products.
In the second use Products with its derivative
and scalar rules, followed by Contacts §4 for
the thirty low fields. On the joint list
use the common retained start of Joint for
every sublist. An argument displayed as
$Uv$ denotes the resulting singleton
coordinate in the second scheme.
In the partition formula its low input
is $v$ itself. The singleton change is
never applied twice. All references below to a
separated observable include the supports
of its gauge arguments, slots and prescribed
read buffers.

At the two lowest positive weights write
$O^i(v;g)$ as in Matching. The vector $v$
is the reading per unit physical volume
and $g$ a profile. The map $U_{d,N}$ of
Matching (2) acts separately on the six
bilinears $V_3$ and the twenty-four
curvature–gluino components $V_{7/2}$
at period $d$ and common cutoff choice $N$.
Write $U_d$ and $U$ for its successive
limits. The estimates of Matching (6)
bound all these maps and their inverses,
for large selected $d$ and sufficiently
large $N$ at that $d$. They commute with
the charge, signed rotations and reflection
maps in the two prescriptions. In particular
they take the two-dimensional space of
covariant supercurrent combinations $S,T$
of Original current (7) to itself, with
the same matrix on every direction and
spin index. This uses the multiplicity
in Original current Lemma 2.

For each chirality there is a nonzero
limiting current in the second prescription
conserved beside the **entire** list, by
Conservation (10). Indeed the unit vector
there has a fixed invertible conversion to
per-volume coordinates by Conservation (2).
Each nonzero component has a strictly
positive reflected test by Matching (3)–(6).
The same holds at each sufficiently large
fixed period after the cutoff limit.
The single-current insertion in Conservation
keeps this property under Contacts §4.
For a separated current there is no
new partition block incident to it.
The possibly changed spectator product
is a sum of spectator products on subsets
of the old supports.

Apply $U^{-1}$ on the components of the
conserved current. In each separated
two-point test the second field can be
any one of the twenty-four components,
since $U$ is onto. Matching (7) therefore
puts this preimage in the kernel of all
the original separated divergence tests.
By Phase §4 the kernel in the covariant
two-dimensional space is precisely
$\mathbb C u_\infty$, the line of Original
current (18). The image is the full line since the
new vector is nonzero. The
same argument uses the reflected spin for
the other line. Thus **the image under $U$
of the original conserved current is
conserved for every spectator of the new
hierarchy**. Testing the line with a
second current suffices to identify it.
It is Conservation (10) that establishes
the result with higher spectators.

## 2. All mixing coefficients and finite tests

Allow arbitrary, even noncovariant,
constant mixing in each of the four
spacetime components. In the space
$\mathbb C^4\otimes V_{7/2}$ of dimension
$96$ use the following two inclusions.

1. The inverse image of a conserved
   four-vector in the new hierarchy
   obeys the original separated two-point
   tests. By All currents Theorem 1(b)
   it belongs to the span of
   $J_\alpha,\bar J_{\dot\alpha}$, the two
   components in each chirality.
2. Every member of that span maps to
   a conserved current by §1.

This proves equality and dimension four
in the second prescription without an
ansatz on the $96$ coefficients. The
independence of the fields follows also
from Matching (3). The space contains
all allowed gauge invariant odd local
polynomials through dimension $7/2$.
One adjoint slot with any derivatives
and no curvature has zero invariant
color projection. Three slots already
have weight $9/2$. With one curvature
and one slot the only invariant color
pairing is the one of $V_{7/2}$. In
particular no invariant odd field of
weight $5/2$ supplies a polynomial
improvement $\partial_\nu\Sigma_{[\mu\nu]}$
of the same current dimension. Requiring
the spinor law of Original current and
the specified chirality leaves one
complex factor by the irreducible spin
action. The reflected factor is its
complex conjugate.

Here is a finite version of the test.
Select independent members of the
original family of two-point functionals
in All currents Corollary 3 until the
common kernel has dimension four.
There are exactly $96-4=92$ rows.
One may use compactly supported smooth
profiles in disjoint balls or finite
unions of such charts. Carry each second
argument by $U$. The resulting rows in
the new scheme have the same rank since
the change on the first argument is
invertible. Let $\mathsf B$ be their
sum of Hermitian squares, in the notation
of that corollary, and order eigenvalues
from the bottom. Then
$$
    \lambda_1=\cdots=\lambda_4=0,\qquad
                              \lambda_5>0 .                         \tag{1}
$$
For the **same fixed tests** at period
$d$ and cutoff $N$ the matrices converge
entrywise in the prescribed order. One
can equally take their second vectors
at $U_{d,N}$ by boundedness and the two
limits. Thus $\lambda_5\ge\lambda_5(\mathsf B)/2$
eventually in this order. This argument
does not require positivity of the
finite-cutoff overlap form. The Hermitian
squares are on the coefficient space.

At each sufficiently large fixed period
the limiting matrix has at least four
independent kernel vectors, the two
chiralities from Conservation §5 including
both components. It has at most four
by the bound on the fifth eigenvalue.
Consequently the four lowest eigenspaces
at the cutoff converge as a single
subspace at fixed period, and then to
the kernel in (1). For example, for any
unit vector $v$ the squared norm of its
component above the four lowest is bounded
by
$$
     \frac{2}{\lambda_5(\mathsf B)}
       \sum_{\substack{1\le i\le92\\\mathrm{chosen\ tests}}}
                          |\ell_i^{d,N}(v)|^2,                       \tag{2}
$$
where $\ell_i^{d,N}$ are these rows.
The same limiting prescription results from
every sufficient collection. With exactly
$92$ rows the rank is at most $92$ even
at finite cutoff, so the first four
eigenvalues vanish identically. Once
the fifth is positive, the kernel has
dimension exactly four. At finite
cutoff it solves just those tests.
With additional test rows the four
lowest eigenvalues can be positive
before taking the limits.

The boundedness of the reference vectors
can itself be tested. If a sequence of
single current components has bounded
pairings with the reflected basis in
Matching §3, the lower bound on the
Hermitian part there gives
$c|v|^2\le |v|\,|G^2_{d,N}v|$. Thus
$|v|$ is bounded. Convergence of the
basis pairings determines the vector
in the two limits by the inverse
matrices. This rules out invisible
divergent mixing in these coordinates.

## 3. Units, normalization and the spectator rule

Use $J$ of Charges §2 in scheme 1 with
the phase of its original choice and
$\bar J$ its reflection. For clarity we
give the conversion before fixing the
modulus. When $v$ is an **orientation**
of the clover current divided by the
reference coupling, its argument in
$O^1$ is, by Original inverse (6),
$$
       (a_0^1)^{-7/2}\,
           h^1 t_0^1\,v/(2/\sqrt{x_*}).                            \tag{3}
$$
Here $a_0^1,h^1,t_0^1$ are the original
reference spacing and slot and curvature
weights, and $x_*$ is the fixed target
of Common. When starting with the column
$O^{[0]}(v;f)$ of Distances (2), whose
root reading is $v$, the argument in
$O^1$ is instead $(a_0^1)^{-4}v$.
Indeed the physical product with that
argument has root array
$(a_0^1)^4D_0(v/(a_0^1)^4)$, where $D_0$
is the original unit column. These are
two input conventions already present
in the original prescription. One
performs the conversion only once.
For example one can start with the
unit vector $u_\infty$ on $S,T$ in the
root convention of Original current (16),
taking $J=O^{[0]}(u_\infty)$ component
by component and reading the coefficient
$a$ below for **that** choice. A common
positive rescaling by $\lambda$ changes
$a$ by $\lambda^2$ and leaves the
normalized result unchanged.

Use $B_1,B_2$ of Action §5, the invariant
color pairings of spin components $(1,2)$
and $(3,4)$ in the two chiralities, with
their original readings. For a compactly
supported smooth profile $g$ choose smooth
cutoffs $f_2,f,f_1$ equal to one near
the support of $g,f_2,f$ respectively.
The word $W$ is outside $\operatorname{supp}f_1$
with positive separation. Use
$t^\nu_{\alpha\dot\alpha}=(\gamma_\nu
C^{-1})_{\alpha\dot\alpha}$ of Action
with $C$ the charge matrix. A repeated
spacetime direction in a smeared flux
denotes the contraction with the
Euclidean gradient. In scheme 1
Charges (6) gives
$$
 \begin{split}
 &\omega_\infty^1\left(
 [\bar J_{\nu\dot\alpha}(\partial_\nu f_1)
       -\bar J_{\nu\dot\alpha}(\partial_\nu f_2)]
       J_{\mu\alpha}(\partial_\mu f)\,B(g)\,W\right)\\
 &\qquad =
 a\sum_{\substack{1\le\nu\le4\\\mathrm{Euclidean\ directions}}}
 t^\nu_{\alpha\dot\alpha}
      \omega_\infty^1\left((\partial_\nu B)(g)\,W\right),
 \qquad (\partial_\nu B)(g)=-B(\partial_\nu g),
 \qquad B=B_1,B_2 .                                                \tag{4}
 \end{split}
$$
Here it suffices to use separated low
fields in $W$. The sign between the
two shells is minus. Interchanging
the two odd currents in the second
term supplies the other minus in
the anticommutator, as in Action
Theorem 3. By Charges Theorems 1–2,
$a>0$, the same number for both
scalars and every admissible test
of that result. The right side
without $a$ is nonzero for some
test with a single distant bilinear,
by Action Lemma 3 and the basis
property of the four matrices $t^\nu$.
Thus (4) reads the modulus from
a ratio of correlations. No vacuum
energy enters.

For a field with original per-volume
argument $v$ use $Uv$ in scheme 2,
writing $UJ$ and $UB$ for this action
on each component. The physical
current in that hierarchy is
$$
     J^{\rm ph}=a^{-1/2}UJ,\qquad
     \bar J^{\rm ph}=a^{-1/2}U\bar J .                              \tag{5}
$$
Reflection intertwines $U$ and
conjugates the phase, so the relative
normalization is fixed as in Charges.
All the factors surrounding $B$ in
(4) are separated from it and each
other in either summand. Matching (7)
therefore gives (4) in scheme 2 with
$UB$, the transformed low spectators,
(5), and coefficient **one**. The
derivative on the right is just the
same profile differentiation in both
prescriptions. A rescaling by a complex
number and its conjugate contributes
the squared modulus. Hence this
normalization is unique up to the
initial phase. The nonzero test and
(1) are independent of which sufficient
spectators are used. The statement
here about the normalization test uses
low spectators only. Its extension as
an identity in a higher spectator
requires a further argument.

## 4. All products and the actual conserved combination

Use Matching (1)–(2) at finite regulators.
If $v$ is the per-volume argument of a
component of $J$, the argument at the
reference of scheme 2 for (5) is
$a^{-1/2} U_{d,N}v$. Its coefficient on
the **unweighted** centered raw stencil
at a microscopic site $y$ in a physical
singleton, including the smooth profile,
is exactly
$$
       a_N^4 f(a_N y)\,
          C^2 a^{-1/2} U_{d,N}v
       =a_N^4 f(a_N y)\,a^{-1/2} C^1 v .                           \tag{6}
$$
Here $C^i$ are the ordered microscopic
matrices of Matching (1), unrelated to
the spin matrix $C$ of (4), and $a_N$
is the common spacing. The two ordered
inverses may not be interchanged. For
mixed experiments always apply the
change to the reference vector **before**
the common retained start. Keep every
incident term of Joint (1), and apply
Contacts §4 with its bilinear output
and full scalar change on the indicated
sublists. Use the same $a^{-1/2}$ for
each incident physical current in that
formula. For a list containing arbitrary
other fields their independent generators
are left unchanged. Apply Derivatives (8)
to their total derivatives.

All such coefficients converge for every
fixed list, including repeated currents
and all collisions. Indeed the partition
formula is finite on that list. The
reference vectors have limits at each
period and then in volume. The joint
distribution bounds of Joint §5 and
Volume §§3–4 allow the finite linear
substitutions on each sublist. For
the scalar coefficients this uses the
normal derivative formula and the
vanishing of tangential derivatives
of Contacts §§3–4. For the bilinear
output use Contacts (4), with its
internal sign converted back to field
order. Pure words on the thirty fields
then equal the full original minimal
products. There is no separate choice
of a joint counterterm according to
which test was used in (1) or (4).

To compare with the actual cutoff
combination in Conservation, project
the **reference** vector of (6) onto
the line of the transported unit
vector $u_{d,N}$ in Conservation (9).
This is the ordinary Hermitian
projection in the two-component
multiplicity space, lifted with the
same matrix for every vector and
spin index. Equivalently, on a
nonzero vector $u$ spanning that
line the projection has matrix
$uu^\dagger/(u^\dagger u)$. The root
to per-volume factor cancels here.
Use the reflected projection in
the other chirality.

At fixed period these projections
converge to the corresponding
projections for $u_d$. The projected
reference vectors and their limits
are bounded. By §1 their difference
from the target vectors has zero
iterated limit,
$$
   \lim_{d\to\infty}\lim_{N\to\infty}
   \left\|\left(1-\frac{u_{d,N}u_{d,N}^\dagger}
                          {u_{d,N}^\dagger u_{d,N}}\right)
                         a^{-1/2}U_{d,N}v\right\|=0.               \tag{7}
$$
It is enough that the projection
have the correct image in the limit.
The norm of the projected vector
is bounded away from zero for all
large selected periods and their
sufficiently large depths whenever
the target component is nonzero.
The scalar multiplying the actual
unit current is therefore bounded
above and away from zero. This
projected choice satisfies the
separated estimate of Conservation
(9) on the physical and auxiliary
marginal at fixed period. At a
physical singleton its weighted bare
stencil is the actual combination
$\hat u_1 S+\hat u_2 T$ of Breaking
(8), with the multiplier fixed by
that projection and its transport.
No conclusion about dropping
$\hat u_2 T$ before transport follows.

For products one can implement the
projection by using the corresponding
inverse images under $U_{d,N}$ for
the original low arguments in the
**entire** partition formula. The
inverse maps are uniformly bounded.
By (7), expanding differences one
argument at a time in a fixed basis
shows convergence to exactly the
same products, using the two limits
in their given order. This is a
continuity argument on **subtracted**
coefficients. A change of a bare
singleton alone with the other bare
counterterms held fixed would not
justify it.

In particular at every sufficiently
large fixed period we have a choice
of conserved currents on the full
cutoff limit, transforming with the
prescribed spinor law, with reflected
partner and with the limit (5). They
are the limits of the projected
choice. In four-space, for every
word $W$ of the joint list separated
from the support of $f$,
$$
 \boxed{\displaystyle
    \omega_\infty^2(J^{\rm ph}_{\mu\alpha}
                              (\partial_\mu f)\,W)=
    \omega_\infty^2(\bar J^{\rm ph}_{\mu\dot\alpha}
                              (\partial_\mu f)\,W)=0 .}            \tag{8}
$$
This uses Conservation (9)–(10) and
the partition observation in §1.
All charge projections used to prove
it were of the **spectator** at fixed
regulators with the same vacuum division.
The conclusion includes the summed
source-saturated topological components
of the chosen background. There is
no independent vacuum normalization
within an index component.

## 5. Changes of prescription and scope

For a fixed product of other fields,
a change supported at a collision of
the current with one of those fields
vanishes on the tests of (8). In the
normalization test (4) both gradients
are supported away from each other
and away from the central field.
Thus even a distribution of arbitrary
finite normal order on a diagonal
incident to one of these currents
cannot alter (4). Equivalently, in
the decomposition by derivatives of
the cutoff function, any such change
acts on at least one derivative of
that function. It cannot change the
coefficient with no derivative,
obtained by setting the function to
one near the relevant support. A
change only among spectators obeying
the sublist rule simply replaces $W$
by the resulting linear combination
on the old supports. For a curl
improvement the symmetric second
profile derivative contracted with
the antisymmetric tensor gives zero,
including in the two disjoint flux
tests. There is in fact no allowed
polynomial one at this weight by §2.

This proves convergence and separated
conservation with the full prescribed
hierarchy and fixes the current by
a physical transformation with the
original nonzero scalar probes. It
does not assert convergence with
the raw current placed at $N$ inside
the original measured experiment.
It does not determine every higher
contact, a Lorentz reconstruction,
a dense operator domain or a mass gap.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
