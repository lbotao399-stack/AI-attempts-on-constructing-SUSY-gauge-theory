# Operator identities for the completed contact rules in a vacuum sector

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November inputs including the profile and support
estimates of Proposition 118.6 and Lemma 118.7 on pp. 954–955,
and the cited adjoint estimates. The donor's (126.22) on
pp. 1038–1040 uses separation. Only the adjoint Products
prescription will be used at coincident arguments.

* [Fibers (1)–(6)](overlap_diagonal_density_fibers_dec26.md)
  **8b774d4f37e5013115ad45d2af33023fc6f9d25b**.
* [Slab (1)–(5)](overlap_diagonal_density_slab_dec26.md)
  **3baf44b89977cfbce4ebb808ea7e96fdb85e9341**.
* [Local (1)–(4) and corollary](overlap_diagonal_density_local_dec26.md)
  **35515869cc1bde938293cc00fcd9a11ad9090df2**.
* [Contacts (1)–(7)](overlap_full_action_contacts_dec26.md)
  **8bfeb1bac0f827d795692e19a75b7237e6197959**.
* [Orders (1)–(5)](overlap_full_action_orders_dec26.md)
  **5abf7d1955d0baebcec3ca7903501f2fb9090f2a**.
* [Ward (1)–(5)](overlap_full_action_ward_dec26.md)
  **607f2d52319db1f4cb2e03dc23d88e2f89852852**.
* [Positive energy (1)–(6)](overlap_full_action_cone_dec26.md)
  **bcb145815c642316efb7af87b585df84a3adaf51**.
* [Covariance (1)–(5)](overlap_full_action_covariance_dec26.md)
  **1557853631869268666bd7bf68d3ff42cfce6106**.
* [Sectors §§1, 4, (1a), (2)–(6) and Theorems 1–5](overlap_schedule_sectors_dec26.md)
  **6796a9758621aeedf3eb7ae0f3dc992f681d19de**.
* [Operators §§1, 3–7, (1)–(10), (19), (24)–(28)](overlap_schedule_operators_dec26.md)
  **5fdc4007b02847b5bae766d53876d553a19fee4e**.

## 1. Passing a local identity to the bounded operators

Keep the hypotheses and limits of Fibers. The
massless adjoint Majorana overlap has periodic
SU(2) links, spin antiperiodic on all axes and
trivial center background. The order is cutoff
then volume, on the selected sequence, retaining
all saturated coefficients with the single
original vacuum. Here $T$ is the original
translation-corrected polynomial product.

Suppose a finite relation between completed
insertions on compact tests is zero in every
pairing with a separated exterior, with all its
positions in $0<x_4<\tau$. Include intermediate
test supports in that slab. Then the relation is
zero as an operator $\mathbf O(\,\cdot\,,\tau)$.
Indeed its matrix elements on separated positive
classes $[G],[F]$ use the exterior
$(\Theta G)T_{\tau e_4}F$ of Positive energy §4
with a common permutation sign for the homogeneous
terms. This is an admissible exterior. Slab (2)
and density prove the assertion. In particular it
holds for all original contact relations of
Contacts, Orders and Ward with compact local tests.

Apply Fibers (2)–(3) to these bounded operator
identities. There are only countably many list
lengths, basis labels, derivative orders, choices
of positive integer multiplicities and finite
reduction priorities. For a compact list of
supports and any strict margins, choose smaller
positive rational margins and finite covers by
rational boxes preserving them. Take countable
dense tests on each such set. For an enclosing
profile required to be one near the inner boxes,
take a fixed such smooth profile and dense
variations vanishing on a smaller neighborhood.
Every allowed profile occurs by extension using
a sufficiently small choice of the boxes. With
no plateau condition use the entire test space.
All the finite operations on the tests are
continuous, including diagonal restriction after
normal differentiation and integration at a
numerical output. Extend in the compact test
topologies as in Fibers §1. Thus on the same set
of full measure, after a countable further
intersection, all the operator identities hold
for the fiber operators $\mathbf O_\lambda$.

For example, for a centered separated null
$V$ at position zero and a list $O_I$,
Contacts (1) gives
$$
 \mathbf O_\lambda\big(T(\overline O(V)\,O_I)(\Phi),\tau\big)
    =
   \sum_{\substack{\varnothing\ne J\subseteq I\\
                    \mathrm{incident\ labels}}}
     \pm\,\mathbf O_\lambda\big(
            T(C_{\{0\}\cup J}\,O_{I\setminus J})(\Phi),\tau\big).
                                                                    \tag{1}
$$
The bar subtracts the **original** mean.
Here $C$ denotes the entire local output of
Contacts (2) with its prescribed arguments,
and the sign moves $J$ to the front of $I$
in the given graded order. An identity output
integrates its own test slot. On an empty
remaining list it multiplies $e^{-\tau H_\lambda}$.
The coefficients and signs are exactly the global
ones. Thus a derivative of a current on a
nonconstant source includes the normal derivatives
of that source even in a pure sector. In
particular (1) for two or more nulls uses every
direct contact of Orders (5). No separated zero
is substituted inside an incident block.

## 2. Charges and translations on both ends

Let $Q_{\alpha,\lambda},\bar Q_{\dot\alpha,\lambda}$
be the two chiral rows of Sectors Theorem 3 with
$\alpha,\dot\alpha$ Weyl components. Use the
unscaled coefficient $a>0$ of Ward (4), the
adjoint relation of Positive energy (1) and the
corresponding currents throughout. Let
$\mathsf q_\alpha,\bar{\mathsf q}_{\dot\alpha}$
denote the enclosing actions on completed lists
of Ward (1). For homogeneous $E$ of parity $|E|$
write $A_\lambda=\mathbf O_\lambda(E,\tau)$.
Each of the following equalities is an identity
of bounded operators after extension from smooth
energy vectors:
$$
 \begin{aligned}
 Q_{\alpha,\lambda} A_\lambda
       -(-1)^{|E|}A_\lambda Q_{\alpha,\lambda}
    &=\mathbf O_\lambda(\mathsf q_\alpha E,\tau),\\
 \bar Q_{\dot\alpha,\lambda} A_\lambda
       -(-1)^{|E|}A_\lambda\bar Q_{\dot\alpha,\lambda}
    &=\mathbf O_\lambda(\bar{\mathsf q}_{\dot\alpha} E,\tau),\\
 [H_\lambda,A_\lambda]&=\mathbf O_\lambda(D_4 E,\tau),\\
 \mathrm i[P_{j,\lambda},A_\lambda]&=
                           \mathbf O_\lambda(D_j E,\tau)
                             \qquad (j=1,2,3).
 \end{aligned}                                                       \tag{2}
$$
Here $D_\nu$ differentiates the test simultaneously
in direction $\nu$ with the plus sign. In particular
the translation flux is the negative of this
operation as in Ward (2).

Indeed for $X$ a charge, its adjoint, $H$ or
a spatial momentum, the operators $Xe^{-uH}$
and the extensions of $e^{-uH}X$ agree and are
bounded for $u>0$. For example Positive energy
(4)–(5) gives
$$
     \|Q_\alpha e^{-uH}\|
       \le\sqrt{2a}\sup_{t\ge0}\sqrt t\,e^{-ut},
     \qquad \|P_j e^{-uH}\|\le\sup_{t\ge0} t e^{-ut}.
$$
The reflected rows use the fixed adjoint matrix.
By Slab (3) choose heat of width $u$ on both
ends. Thus $X\mathbf O(E,\tau)$ is defined
everywhere and bounded, and $\mathbf O(E,\tau)X$
has a bounded extension. For the charges use
Positive energy (6) on the original core. For
translations apply the test derivative formula
there to the inserted product and subtract the
derivative of the shifted input. These prove the
global bounded identities.

Sectors Theorem 3, (2) of Positive energy and
the charge bounds there give the same heat
sandwiches fiberwise. For the unbounded generators
this uses their decomposed graphs on inputs after
the heat has acted. Hence each bounded identity
decomposes. Apply §1 with smaller rational $u$
on each compact range. Continuity of the bounded
forms on tests follows from Slab (2)–(3). This
proves (2) simultaneously, including the formulas
of Ward (1) on the right by §1.

The same reasoning with extra powers of energy
covers finite products of rows on either end.
Consequently repeated graded commutators satisfy
the two zero same-chirality brackets and the mixed
bracket of Ward (4) with its exact contact
coefficients. For clarity, if $\delta_{\alpha}$
and $\bar\delta_{\dot\beta}$ denote the first two
left actions in (2), the latter bracket is
$$
  \{\delta_\alpha,\bar\delta_{\dot\beta}\} A_\lambda
    =-a\sum_{\substack{\nu=1,\ldots,4\\\mathrm{Euclidean\ metric}}}
             t^\nu_{\alpha\dot\beta}\,
                      \mathbf O_\lambda(D_\nu E,\tau)
                                                                    \tag{3}
$$
with $t^\nu_{\alpha\dot\beta}=(\gamma_\nu\mathsf C^{-1})_{\alpha\dot\beta}$ of Ward §3. A numerical inner
output has zero subsequent variation at that slot.
The improvements in the integrated bracket still
vanish by the symmetric Hessian contraction of
Ward §3. The adjoint sign in Positive energy (2)
changes the sign of the mixed bracket in the
Hilbert adjoint convention.

## 3. Compatibility with the spacetime operators

Applying (2) to $\Omega_\lambda$, which the charges
annihilate by Sectors Theorem 3, yields
$$
       Q_{\alpha,\lambda}[E]_\lambda
                          =[\mathsf q_\alpha E]_\lambda,
 \qquad
       \bar Q_{\dot\alpha,\lambda}[E]_\lambda
                          =[\bar{\mathsf q}_{\dot\alpha}E]_\lambda .
                                                                    \tag{4}
$$
The completed classes span a dense heat-invariant
domain by Fibers §2. It is invariant under the
right sides, with enclosing profiles chosen in
positive time. By the heat approximation in
Positive energy §3 it is a core for the closed
charge rows and their adjoints. Explicitly,
for a vector in a given graph first take its
heat regularization, then approximate the
unregularized input in norm by those classes
and use the fixed-time bounded heat estimate
for that row. This identifies the closures,
including on vectors outside a chosen half-power
domain.

On $\mathcal D_{\infty,\lambda}$ the real-time
fields of Sectors Theorem 3 and all slab operators
act continuously in the energy graph norms by
Operators (5) and Slab (3). The domain is
invariant also under the charges and physical
translations. For a finite product of these
operators apply the commutator identity to
one factor at a time, with the sign of each
preceding odd factor. On the real-time fields
the rule is Operators (8), with the coefficient
of the one-field flux of Ward (1) in the same
coordinates. On a completed insertion it is
(2) with every incident subset, including
(1). The closed global charges in these rules
are the same by (4) and Local. In particular
no second choice of the current scale is
made on the diagonal or in a sector.

This preserves the fixed power-counting contacts
under disintegration, in either presentation when
the actions are transported by Covariance (5).
It neither identifies the insertions with arbitrary
microscopic measurement variations nor supplies a
localized real-time cutoff limit on a vector
created by an arbitrary Euclidean slab. Those
limits in Operators (10), (28) use the real-time
local polynomial domain.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
