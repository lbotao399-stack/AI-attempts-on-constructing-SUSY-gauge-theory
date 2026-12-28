# An invertible finite contact operation at the elementary positions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **3854b445723dc42df7d2602ccdbc5ff6c3feaca7**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the inputs of the following estimates on the common real trajectory.

* [Contacts](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Cells](overlap_equation_cells_dec27.md)
  **af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**.
* [Hits](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Remainder](overlap_equation_gauge_dec27.md)
  **232e958729f7372077482b5c6c944956b7b68348**.
* [Incidence](overlap_absolute_incidence_dec27.md)
  **e70debad426b8097ac39889fa02a54cab85f3ee5**.
* [Rows](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Super](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [OriginalBlock](overlap_microscopic_marks_block_dec26.md)
  **c59bd402aae03b0d063e9504350be1bb5e587fdd**.
* [Absolute](overlap_absolute_ward_dec27.md)
  **b32307c546a36d3abd8fbba5aa6858bae6acee8d**.
* [Limits](overlap_measured_limits_dec28.md)
  **d032ce9b9835b93611b90a7210eb0ed6f75eec35**.
* [Nested](overlap_measured_nested_dec27.md)
  **907afb36d315d9771b3f07f3d11f3f81864091a0**.
* [Batches](overlap_dimension_four_batches_dec27.md)
  **ba74552ecbb592d43686ca57ebbec53f13af80ee**.
* [Approx](overlap_equation_application_dec27.md)
  **dec450381688d2fd4f7a8bd12cf6a28cea29098d**.
* [Matrix](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.
* [PhysicalWard](overlap_original_current_ward_dec27.md)
  **5ebe06f7204ec638758fd011d6a364b08e2ecc68**.
* [Order](overlap_gap_ward_ordered_dec27.md)
  **b2bf9f90cbcfe5e63dd023f240339b1b9c12dd95**.
* [Operators](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Saturation](overlap_mixed_saturation_dec25.md)
  **1972710290d70692250ab243de52412510168aec**.
* [DD](overlap_physical_current_deletions_dec26.md)
  **edab90a8a9682744de1942fb76ac6a3278f9a0cc**.

## 1. Keep the scalar forms on the original list

Use the original physical stencil of
Limits §1 or its curvature lift, with
the stated root, and the measured sources
of Contacts §1. A single stencil is
distinguished. Its root is at $x=ao$
in physical coordinates with fine
spacing $a=a_N$. Use the full centered
output at the retained level $t$.
All operations below take place before
the physical reading or gauge average.

Use the left odd sources $\xi,\eta,\zeta$
for the equations, ordinary fields
and output coordinates. At the fine
end put $r=\sqrt a\,V^T\eta$, $z=B_t^T\zeta$
in terms of the ordinary rows $V$ and
the actual column $B_t$. Use $F$ for
the equation rows before the half-overlap
$D$, $C$ for the charge matrix and $N$
in a quadratic form for the shared birth
matrix. Take the characteristic polynomial
$\Phi(\Psi;\cdot)$ of Operators (1) for the
original occupied vector $\Psi$.

The elementary equation correction is
$\exp(-\xi^T F D C^{-1}F^T\xi/2)$ on
the combined list, also when equation
columns are repeated. After using it,
the scalar exponential independent of
the physical stencil and of the output
is exactly
$$
  \exp\left\{\xi^T F C^{-1}r+
                \tfrac12\eta^T N\eta+
                \tfrac12 r^T C^{-1}r\right\}.                      \tag{1}
$$
It always remains on the **original**
links, with the actual spin transitions,
placements and normalizations.
Keep the auxiliary odd column $\theta$
of Hits (5) for the ordered derivatives
of the stencil. For instance a cubic uses
three polarized entries. For the centered
output used here the remaining factor
is exactly
$$
 \exp\left\{\theta^T C^{-1}(F^T\xi+r)
                    +\xi^T F C^{-1}z+r^T C^{-1}z\right\}
                   \Phi(\Psi;\theta+r+z).                          \tag{2}
$$
This is Cells (1) and Hits (5) before
applying the derivatives. The two orders
of a mixed form agree by the skew
transpose and odd interchange. Use
the same formula with the specified
deletions for a removed output block.
The physical self form and the physical
cross with the centered output have
already been removed, including in
the cubic. These prescriptions do
not remove a contraction with an
elementary variable in (2).

For each physical or measured position
use its own polarization, allowing fields
of identical type on different positions.
Call a measured label unpaired if taken
from (2), as opposed to (1). Thus a
contraction of an elementary label
into the stencil in (2) is unpaired
in this nomenclature. A birth pair is
always in (1). All coefficients use the
common permutation sign. These identities
hold also when a kernel line is compulsory,
since Saturation §1 requires its top form
in $\Phi$. An exponential factor does
not supply that form.

## 2. Contact and its inverse

Choose the same smooth real even
near-diagonal function as on a pair
in Batches (1), denoting it by
$\eta_E$ to distinguish it from the
ordinary source. At common level $q$
of spacing $a_q$, let
$$
             \eta_E((av-x)/a_q)
$$
act on the fine site $v$ of a measured
column. Use periodic copies in the
chosen lifts. It equals one near zero.
The physical factor $F_q$ of Approx
§3 for the **other physical labels**
is kept separate from this operation.

In (2) alone change the columns
$F^T\xi$ and $r$ at each fine site to
$$
 \begin{aligned}
          &(1-\eta_E((av-x)/a_q))(F^T\xi)(v),\\
          &(1-\eta_E((av-x)/a_q))r(v).
 \end{aligned}                                                      \tag{3}
$$
Do this on the columns before contraction
with $\theta,z$ or the occupied vector.
The $z$ column itself, $D$, the physical
stencil, the links and (1) are unchanged.
In particular this is **not** the
replacement of a measured source row in
the action or in its own equation
subtraction. The site is the point at
which the column reaches the fine
letter. A cell corner or the anchor of
a ray need not be at that point.

Here is an operator construction of
(3) and its inverse using only the
finite list. For a polarized ordered
coefficient, write $A$ for the set
of labels taken from (2) and let $v_i$
be their fine sites after expanding
their columns. Hold these sites
temporarily fixed. For $B\subseteq A$
retain the exact coefficient at these
sites and **set aside** the directions
on $B$ as designated insertions in (2).
Equivalently take their left source
derivatives in the original extraction
order first and retain the corresponding
direction tensors, restoring the
permutation into that order. Then take
the coefficient on the complement
using the same (1) and (2) with those
labels omitted. For example a direction
in the argument of $\Phi$ inserts
that centered letter in the ordered
subword. A direction in the first
exponential in (2) has precisely the
mixed incidence there. Include all
placements in both cases. This is
polarization of the original finite
polynomial. It uses no propagator
through a deficient component.

Write $K_B$ for this array of insertions,
already evaluated if desired, with the
coefficients of the set-aside directions
included. The variable indexing $K_B$
records exactly which labels have been
set aside. The other labels may be
further expanded or summed afterwards.
The operation on the array is
$$
      K'_B=
        \sum_{\substack{L\subseteq A\setminus B\\
                         \mathrm{incident\ subsets}}}
          (-1)^{|L|}
          \left(\prod_{\substack{i\in L\\\mathrm{incident\ slots}}}
                    \eta_E((av_i-x)/a_q)\right) K_{B\cup L}.       \tag{4}
$$
The $B=\varnothing$ entry on all
pairings gives (3). Conversely
$$
      K_B=
        \sum_{\substack{L\subseteq A\setminus B\\
                         \mathrm{incident\ subsets}}}
          \left(\prod_{\substack{i\in L\\\mathrm{incident\ slots}}}
                    \eta_E((av_i-x)/a_q)\right) K'_{B\cup L}.       \tag{5}
$$
Indeed the signs of the original
odd permutations have already been
restored in each designated insertion.
Setting aside two disjoint sets gives
the prescription on their union, by
associativity of ordered coefficient
extraction with this sign. Thus the
coefficient on a remaining set $J$
in the composition, apart from its
common product of close factors, is
$$
       \sum_{\substack{L\subseteq J\\\mathrm{subsets}}}
                                  (-1)^{|L|}
         =\begin{cases}1&J=\varnothing,\\0&J\ne\varnothing.\end{cases}
$$
Each designated insertion can be made
on its own labels before choosing the
other labels or pairings. Indeed on
the unexpanded polynomial take the
indicated derivatives only in (2) for
those labels and omit them in (1).
Every pairing of the other labels is
then the original one on the complement.
In particular (4)–(5) work without
selecting a matching from a spectator
list to define a contact.

Inversion is on the insertion array.
It does not invert multiplication
by the function $1-\eta_E$, which
has zeros. In particular it cannot
infer a discarded contact from the
completed vacuum coefficient alone.
The terms with $L\ne\varnothing$
in (4) are the prescribed finite
changes. Each has support where
**all** designated sites of $L$ have
distance at most $C a_q$ from $x$.
The actual transports into those
sites are retained, even on a cell
of fixed positive width. For a
position derivative use the product
of (4) with the original test before
taking that derivative, as specified
in §4.


## 3. Individual contacts on a physical stencil

For clarity expand just the physical
derivatives in (2). On three ordered
slots of the stencil denote by
$\theta_1,\theta_2,\theta_3$ the three
independent polarization parameters,
and by $e_i$ the corresponding entries
of $C^{-1}(F^T\xi+r)$ with their original
directions. Put the $\theta$ variables
on the left in $\Phi(\Psi;\theta+r+z)$
and use $\Phi_{ij},\Phi_i,\Phi_{123}$
for the ordered coefficients and
$\Phi_\varnothing$ for its value at
$\theta=0$. The other exponential factors
are carried along unchanged in this
calculation. The physical extractions are
$$
 \begin{aligned}
 [\theta_1]&:\quad \Phi_1+e_1\Phi_\varnothing ,\\
 [\theta_1\theta_2\theta_3]&:\quad
      \Phi_{123}
         +e_1\Phi_{23}-e_2\Phi_{13}+e_3\Phi_{12}\\
    &\qquad{}-e_1 e_2\Phi_3+e_1 e_3\Phi_2-e_2 e_3\Phi_1
                -e_1 e_2 e_3\Phi_\varnothing .                    \tag{6}
 \end{aligned}
$$
In the middle row the chosen $\theta$
crosses zero, one or two earlier slots.
For the two-shift row there is also the
minus sign within a pair of shifts,
since $(\theta_i e_i)(\theta_j e_j)
=-\theta_i\theta_j e_i e_j$.
The triple takes three transpositions
of this kind. This proves (6) also for
a sum of coordinate monomials. The
operator coefficient of the cubic has
the sign specified in Super (9) and
Hits §1, opposite to that of its
field-order expression relative to a
single slot.

Thus, for example, with **one** elementary
equation label and no other elementary
label, the part hitting the cubic is
the three signed two-slot terms on the
first continuation line of (6), with
$e=C^{-1}F^T\xi$. It is a bilinear
in the remaining centered slots. It is
not in general a numerical subtraction.
The one-slot contributions include
those of Super (9a) with their original
trace and open kernel. The term with the
equation on the output is the unshifted
polynomial times $\xi^T F C^{-1}z$.
In (4) for this one label the change
is minus the sum of precisely these
terms with the close factor on the
chosen equation column. Formula (5)
adds them back with the opposite sign.
In particular on any projection reading
a mass operator in the bilinear, the
same two-slot operator with its own
physical mass coordinates is restored.
No number has been substituted for that
projection and no finite part of the
bilinear has been inferred from the
combined Ward identity.

For three equation shifts the actual
overlap coefficient before the operation
is Incidence (1),
$$
   -\frac{Z_N g^2}{4h_N t_N}
     \sum_{\substack{o\\\mathrm{fine\ sites}}}
        \sigma(o) f(ao)\,\gamma^\nu e^i(o)\,
             e^T C(\mathcal X_{\nu i}(o)D)e ,
       \qquad e=C^{-1}F^T\xi .                                    \tag{7}
$$
Here $g$ is the bare coupling, $h_N,t_N$
the slot and link units, $Z_N$ the current
factor of Limits, $\sigma$ the chosen
common root mask or one, $\gamma^\nu$
the Euclidean Clifford action, and
$\mathcal X_{\nu i}(o)$ the two original
link placements of Super (9) in direction
$\nu$ and adjoint color $i$. Use the
Euclidean and invariant adjoint metrics
of that formula. In each summand (3)
sets the factor on $e(o)$ to zero.
The seven nonempty subsets in (5)
restore the entire coefficient exactly,
with both kernel ends at their own
sites. The sign on $Z_N\mathcal E_2$
is opposite. Indeed
$b_6=G_W+G_w-\mathcal E_2$ and both
force terms are linear. At general
counting widths this is an exact
restoration of (7), with **no** claim
of the fixed-site bound Incidence (2)
on that larger family. It is essential
to take this restoration on the same
link configuration and the proper
complementary coefficient of (1)–(2),
including every output incidence.
Multiplying a limiting lower coefficient
by a possibly divergent finite contact
is not justified.

## 4. Difference in a Ward identity

At fixed $A$ and sites let $G$ denote
the product of the $|A|$ factors in
(3), and include $F_q$ in $G$ when
also using the physical pair cutoff.
Write $\varphi$ for the initial joint
test. The positive central difference
$\partial^c_\mu$ acts on the distinguished
coordinate with the original spin lift.
Writing $+$ and $-$ for the shifts
$x\mapsto x\pm a e_\mu$ along the
Euclidean coordinate vector $e_\mu$,
$$
  \partial^c_\mu(G\varphi)-G\partial^c_\mu\varphi
       =\frac{(G_+-G)\varphi_+-(G_--G)\varphi_-}{2a}.              \tag{8}
$$
In particular this operation contains
the profile jets of the narrow contacts.
It is essential to difference the
**whole** product, not just the
remaining profile.

For the finite row and current pairs
$R,P$ of Limits (1), take the difference
between $R(G\varphi)$ and
$P(\partial^c(G\varphi))$ on this term.
The sum of these differences on the
six breaking terms less the difference
on the variation is zero. To check it,
use Rows (1), the sum of the six
$\kappa_N^i$ in Approx §4 and Matrix (1).
They give respectively the stencil
$-Z_NO_1$, with $O_1$ the bare clover
divergence, and the current
$r_N J_N^\sharp$, with multiplier
$r_N$ and gamma-traceless projection
as in Absolute (9). Before any removal
of a position, the former is exactly
the latter on the positive derivative
by central summation by parts.
The identities of the stencils are
polynomial identities before applying
the extractions (2) and (6). They
therefore hold on the **same** specified
elementary subset and its fine sites.
When moving a difference from the
stencil, all sites $v_i$ are held fixed,
so the shifted values of $G$ are exactly
those of (8). The spin signs on both
sides of a seam cancel. The remaining
operators on the complement are linear
on this equality. Summing over subsets
and sites proves the assertion.

In particular this construction makes
no change to the relative link velocity.
For the raw identity use Absolute (10)
or Order (1)–(2) before the centering
and the new contact operations. Restore
the centering differences on the incident
columns as in PhysicalWard (2) and the
cubic self conversion of Approx (11).
The original derivative on any Borel
measurement is the transpose on its
**whole** coefficient, including the
conditional law. Equations (4)–(5)
are a change of the extracted products
after that identity. They do not use
a Leibniz rule on two Borel functions
or infer that the link derivative of
a column vanishes on the contact.
In particular no small factor multiplying
an unestimated gauge equation was
discarded. These are finite identities,
not separate limiting statements for
the raw contacts.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
