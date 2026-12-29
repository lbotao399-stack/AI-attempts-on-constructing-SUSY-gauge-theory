# Separate short-distance tests on every fixed space of local fields

Use [Transport](transport.md) with the zero-energy selection.
The comparison below uses the **same** normalization as
[Line (4)–(5)](../overlap_physical_current_line_dec26.md).
One calculation uses the shell and the other uses the two
literal velocities. The comparison is on all invariant free
jets modulo the free equations. There is no use of a smooth
background as an estimate on the interacting law.

## 1. Counting on representatives

Fix any finite upper weight, including the extra half needed
for the outputs. Use the interior level $q$ of
[Short §§1–2](../overlap_schedule_short_distance_dec26.md)
and the map $I_q$ of
[Symmetry, Theorem 3](../overlap_schedule_symmetry_dec26.md)
from the free coordinates to the physical ones. The letter $q$
in this section is a level, distinct from the relative coefficient
$q_N$. In the common reference at level $r$ with spacing $a_r$
the matrix is $a_r^{-4}\mathcal L_{q,r}^{-1}E_q$. Here
$\mathcal L$ is the upward lift and $E_q$ is the matrix of
the Wick stencil readings of Short (6)–(8).
They include the changes of slots and profile units. This is
a triangular invertible identification for every sufficiently
late fixed interior $q$. Use the same $r$ on the finite range
and convert back by Short (4). On an input use the coordinates
$I_q$ on the individual fields and extend to profiles by the
given derivative rule, including
$I_q^{-1}e_\nu I_q=a_q^{-1}e_\nu$ of Symmetry §8. Here $e_\nu$
puts one derivative on the profile and $a_q$ is the spacing.
The scalar factor does not change the slot count.

There are two different matters in an output. Its value as
a separated field is a quotient class. Its value beside
coincident fields requires an actual column.

* In the space $\mathcal V_{\bar w}$ of labels through top
  $\bar w$ with profile derivatives, the free null space
  $\mathcal N^0$ is homogeneous in the number of fermions.
  Indeed each polynomial multiplier in
  [Equations (1), Lemma 1](../overlap_schedule_field_equations_dec26.md)
  can be taken in one type. The free equations and integration
  by parts preserve this grading of their span. Choose a
  homogeneous complement, nested in the tops. One can choose
  it invariant under proper signed permutations, charge modulo
  four and reflection, by using invariant positive inner
  products within each homogeneous summand.
* For the interacting null space $\mathcal N$ use Equations,
  Theorem 1. In the coordinates $I_q$ its inverse image tends
  to $\mathcal N^0$. Thus the same complement works at every
  sufficiently large $q$ with uniformly bounded projections in
  these coordinates. Explicitly, projection to $\mathcal N^0$
  along the complement restricts to an invertible map on
  $I_q^{-1}\mathcal N$ with inverse tending to the inclusion.
  Otherwise a converging subsequence of unit vectors in
  $I_q^{-1}\mathcal N$ would limit to a unit vector in the
  intersection of the complement with $\mathcal N^0$.
  Lift the free null basis by this inverse, and give each lift
  its **basis** count. Use the complement itself on the remaining
  coordinates. Then carry both sets by $I_q$. This counts on the
  whole output without throwing away a null insertion. The tag
  preserves $\mathcal N$ by construction. It need not agree
  with naive counting on the original interacting equation.
  The basis construction restricts to the smaller tops by
  nesting and equality of null spaces on lower labels.
* Keep the scalar as a separate coordinate with count zero.
  One can use centered fields with the actual finite mean
  on the scalar, by
  [Contacts §1](../overlap_full_action_contacts_dec26.md).
  Nothing is divided by a mean. For an input in an equation
  class use the indicated complement to specify a separated
  representative. For a product keep the specified actual
  inputs including any requested independent columns.

All these choices are at a fixed reference, before varying
the physical sources. In particular the projection at an
output can be made in the **limiting** basis throughout the
two limits. It is a bounded fixed matrix for that top and $q$.
The limiting subspace and equivalently the required projections
are determined by the finite separated tests of Null (17).
One may instead use the finite projections on the same converging
subspaces after their ranks stabilize. The matrix inverse identity
in [Amputation §2](amputation.md) gives the same limit.
This choice at any finite range can be extended to all higher
weights by adjoining bases successively, with the earlier
coordinates unchanged. The proof of the fixed-prescription limits
in Transport does not require a uniform bound in the top.

## 2. Phase of the shell in the original clover frame

Let $a$ denote the positive translation coefficient for the
transported older pair as in
[Modulus (1)](../overlap_absolute_modulus_dec27.md). Write
$\kappa$ for the constant taking the current in the channel
being used from the original Matrix units to the transported
older one. Use its conjugate in the reflected channel.
In the original units, let $J^\sharp$ be the limit of
$Z_NS$ by [Matrix (2)](../overlap_original_current_matrix_dec27.md).
In the free frame take the literal stencil
$S_\mu=\gamma(F)\cdot\gamma_\mu X$ of
[Charges (3)](../overlap_physical_charges_dec25.md),
with positive output. We show
$$
 \lim_{\substack{q\to\infty\\\mathrm{interior}}}
       a_q^{-1/2} I_q^{-1} J^\sharp
                 =\frac{\sqrt a}{4|\kappa|}\,S .                    \tag{1}
$$
This fixes the phase relative to the bare shift. The theorem
on the free limit in Symmetry by itself allows varying phases.

First check the sign of the one-column transport. By
[Parts (9)–(11)](../overlap_schedule_regulator_parts_dec27.md)
each step is diagonal on $S,T'$ and acts by one scalar on
$S$. Its scalar is real. Here is the application of
[Phase §5, (7)](../overlap_current_phase_dec25.md) to the
changing schedule. On a spinor the antiunitary is
$u\mapsto J_{\rm spin}\bar u$ of
[Lifts §1](../overlap_occupied_lifts_dec24.md). Both the
incoming and outgoing operator stencils on the sharp component
transform by the same $-J_{\rm spin}$ on the open spin.
For field order there is the same opposite sign at both ends.
Indeed $\bar\gamma_\mu J_{\rm spin}=J_{\rm spin}\gamma_\mu$,
the adjoint matrices and clover components are real and
$J_{\rm spin}$ commutes with chirality. The paired occupied
projections and the lifted contractions intertwine the
antiunitary. For the changing band the finite factors in
[Bands (3)](../overlap_schedule_bands_dec26.md) are real
position averages, and conjugation interchanges opposite
momenta, including the spin signs. Each real wave coefficient,
test of a bad box, probability and order average stays fixed.
Group conjugate contour pieces on their common supports as
in Lifts. Radial readings on a real link and each column
inverse intertwine by induction, including at an index change.
The column normalization is real. Cancel the same invertible
spin matrix at the two ends. This proves reality before
taking a product of the scalars.

By [Columns (2), (5)](../overlap_schedule_columns_dec26.md),
after multiplication by the positive step ratio to the
power $7/2$ the distance to
$(t_s/t_{s+1})(h_s/h_{s+1})$ is at most $L^{-9/10}$ in
the stated norm, for a step of ratio $L$ from $s+1$ to $s$.
The scalar bound follows by applying the matrix bound to
a unit vector in the invariant space. The center is at least
$1/2$ by Columns and [Step (1)](../overlap_schedule_step_dec26.md).
Hence every sufficiently late factor is positive, including
all levels between the fixed late $q$ and the moving $N$.
The volume factors are positive. At the fine end use $Z_NS$
with $Z_N>0$ and the positive smearing factors of Matrix.
Its reading at $q$ is a positive multiple of $S$.
At $7/2$ there is no other lower odd field or derivative.
The limit at fixed $q$ is nonzero by Matrix, Parts, Theorem 3,
and invertibility of the fixed-level lift. This proves the
positive sign at $q$. The change $E_q$ on this type is
$t_q\sqrt{\beta_q}h(q)$ times the identity up to an error
bounded by $C\varepsilon_q^2$ by Short after (9), with $h(q)$
the slot weight at that level. The reciprocal of the leading
factor grows at most as a fixed power of $P_q$ of Short.
Consequently the relative error tends to zero.
Both sides of (1) use field order, converting each spin count
as in [Reflection (13)](../overlap_schedule_reflection_dec26.md).

Finally use Symmetry §8(b) in the normalization of Charges.
The only free conserved component is a multiple of $S$.
Its translation coefficient is $-2c_1c_2=16$ by Charges
(1)–(4), since $c_1=2$ and $c_2=-4$. Thus the modulus for the
transported older current tends to $\sqrt a/4$. The sharp
projection already has that whole leading coefficient, since
$S^\flat=0$. Dividing by $|\kappa|$ and using the sign just
proved gives (1). The full current has the same limit, with
the trace part tending to zero **in these rescaled coordinates**.
It has a nonzero trace at fixed physical scale by Axial (7).

## 3. Two independent evaluations of the leading action

Use the physical conversion of Line (5). On each side of
the comparison below display the coefficient after taking
out the **same** phase $\kappa/|\kappa|$ of that conversion.
Restore that phase on both entries in physical units.

**Literal velocity.** In the units of the free curls in
Short §2 an infinitesimal link is measured by
$\sqrt{\beta_N}\log U$, and a gluino has the unweighted slot
of Short (6). Take the coefficient of the linear jet at the
identity in [Finite (2)](../full_amputated_susy_contacts_dec07.md)
with the two endpoints of
[the original variation (11)](../ward20_current_and_defect.md).
For a plateau current test the common dimensionless factor
is $\sqrt{a_N}$ times the physical conversion. The
coefficient acting on $X$ and the one acting on the gauge
potential, respectively, are
$$
 \begin{aligned}
 -2\,\frac{|\kappa|}{\sqrt a}
       \frac{\sqrt{a_N}Z_N}{h_Nt_N\sqrt{\beta_N}}
              &\longrightarrow -\tfrac12 ,\\
 2\,\frac{q_N}{2}\frac{|\kappa|}{\sqrt a}
       \frac{\sqrt{a_N}Z_Ng_0^2\sqrt{\beta_N}}{h_Nt_N}
              &\longrightarrow 1 .                              \tag{2}
 \end{aligned}
$$
These are [Modulus (2)](../overlap_absolute_modulus_dec27.md)
with the minus from transposing $\gamma(F)$, and the two
oriented endpoint values in the leading link jet. They use
the original collar shift. In the clover the four orientations
times the derivative of $U_p-U_p^{-1}$ give $4\cdot2/8=1$.
A constant velocity has zero circulation. Its linear part
gives the indicated curl with positive orientation, since the
two opposite parallel edges enter with opposite signs.
Explicitly the common shift of the two endpoint samples of
a given edge cancels in the difference with its translate.
A difference on each further jet has principal coefficient
one, by Taylor expansion of the two samples with weights
$1/2,-1/2$. The variation of a transport in a covariant
difference introduces an additional gauge coupling in these
free units. The coefficient of the variation of the
unscaled link is the second line of (2) divided by
$\sqrt{\beta_N}$. At each fixed jet order this gives zero
in the free symbol. Equivalently one first linearizes the
connection and then differentiates the ordinary jets.

Thus for plus output component $\alpha$ the two leading
actions on the free letters are
$$
\begin{array}{c|cc}
 & X_\beta & F_{\mu\nu} \\ \hline
 L &-\tfrac12(\gamma(F)C^{-1})_{\alpha\beta} &0\\
 G &0 &\partial_\mu(\gamma_\nu X)_\alpha-
                     \partial_\nu(\gamma_\mu X)_\alpha .
\end{array}                                                        \tag{3}
$$
Here $\beta$ is a plus spin coordinate. Both entries on a
minus letter are zero. The opposite charge has the reflected
form. Equation (3) is a calculation of the literal principal
terms, without using a flux to determine their relative sign.

**Interacting shell.** Take the singleton with all its
terms (4) of Transport. On the plateau only $\gamma=0$ in
that equation remains. Its class for the positive derivative
is $\mathsf Q$ by [Ward (1)](../overlap_full_action_ward_dec26.md)
and [Fields (1)](../overlap_full_action_fields_dec26.md).
The two rows in (3) of Transport sum to the **negative** of
that flux in the limit. The trace of a scalar output is not
needed here, since the comparison is on centered classes.
Use the two limits first, at each fixed chart $I_q$.
The charge maps in that chart, multiplied by $a_q^{1/2}$,
converge by Symmetry, Theorem 3(b) and (1) above. In the
displayed units of (2) their negative sum for the positive
enclosure is governed by $-\mathsf Q^0/4$, where
$\mathsf Q^0$ is the free flux of Charges (3).
In more detail, the positive enclosure tends to
$\mathsf Q^0/4$, so $L+G$ tends to $-\mathsf Q^0/4$.

For each fixed homogeneous input of count $k$ use the free
complement of §1. In these coordinates the projections onto
output counts below and above $k$ are fixed matrices on the
complement. The null part stays in the null space under the
transported tag. The limit therefore commutes with these two
projections. The free flux is an odd derivation by Charges,
Lemma 1. Its gluino term replaces one $X$ by a curvature
with coefficient $2$. Its gauge term replaces one curvature
by the indicated curl with coefficient $-4$. Ordinary
derivatives commute with these replacements. On a polynomial
each term has exactly one such replacement and the sign
$(-1)^p$ for $p$ preceding odd letters. Its count is
$k-1$ or $k+1$ respectively. The free equations are
homogeneous in this count and are preserved by the sum.
As the two changes on homogeneous inputs land in distinct
summands, each descends separately. Consequently the two
projected actions, each on its own, converge to exactly
(3) on **every invariant jet polynomial**. This includes
derivatives, the two spin frames and arbitrary fixed
multiplicities. The finite-dimensional argument gives
matrix convergence for every fixed top.

This test uses the prescription at each fixed reference $q$,
then moves the reference for the short-distance comparison.
It is not an interchange of the fine cutoff and the moving
reference. No assertion of commutation of a fixed degree
projection with an unbounded interacting change of scale is
needed. Transport §3 gives the full local mixing at fixed
reference, including the terms that vanish in (3).

## 4. A generator on which both terms are nonzero

In the spin coordinates of Symmetry (6) use the color dot
and the field $\bar F_{\dot\beta\dot\gamma}\cdot X_\rho$
of weight $7/2$. The dotted pair is the symmetric curvature
of the opposite chirality. The plus output of the free
enclosure on this field is
$$
 k_1\,\bar F_{\dot\beta\dot\gamma}\cdot F_{\alpha\rho}
    + k_2\,(\partial_{\alpha\dot\beta}\bar X_{\dot\gamma})
                      \cdot X_\rho .                              \tag{4}
$$
Here $k_1,k_2$ are the nonzero spin-frame conversion
coefficients of Symmetry (6) for this free flux, unrelated
to the cutoff coefficient of the same name. The derivative
is symmetric in the dotted slots modulo the free Dirac
equation. The sign is plus because the curvature is even and
the derivative of it remains in the first position.

Neither summand vanishes in the free quotient. In the
complexified jet algebra keep one color. For the first take
independent constant components $F_{\alpha\rho}$ and
$\bar F_{\dot\beta\dot\gamma}$ with all spinors zero. For
the second take a constant plus component and an independent
odd first derivative in the symmetric dotted component,
with curvatures zero. The affine dotted spinor satisfies
the free equation since contraction with the alternating
tensor gives zero. The product of the two distinct odd
coordinates is nonzero. These evaluations implement the
reduction by Equations (1), including integration by parts
by applying its map $D$ to the polynomial first. They do
not test an integrated total derivative on a constant
profile. One output has count zero, the other two.
Hence at each sufficiently late fixed reference the
corresponding physical marked gluino and gauge blocks are
both nonzero. Each is detected by finitely many separated
tests, by Null (17). Assigning the entire physical current
to either direction fails this test.

**A fixed-scale gauge coefficient.** A different polarization
has a useful exact comparison. Use the plus spinor
$Y_\alpha=\gamma(F)\cdot X_+$ of
[Enclosure (1)–(7)](../overlap_absolute_enclosure_dec27.md)
in the reflected equation, with input $Z_N[Y_\alpha]/\beta_N$.
On a plateau beside the charge-two detector of that note
the direct gluino hit vanishes. The reflected shift selects
the opposite chirality. In the equation presentation any
remaining deletion at the one spin slot multiplies the
vanishing charge-two matrix element. The charge-two output
has top four, so there is no zero-slot term, and a four-slot
term would need weight six. There is no number. In the
charge-adapted coordinates the whole contact thus has count
two and belongs to the gauge action. By Enclosure (7) and
Modulus (1) its detector value in **original** units is
$$
 -\lim_d\lim_N
       \frac{2a_Ng_0^2 Z_N^2}{h_N^2t_N^2} D_{d,N}
       =-\frac{a}{2|\kappa|^2}\lim_d\lim_N D_{d,N}.                \tag{5}
$$
Here $D_{d,N}$ is the derivative of the normalized plus
mass tested with $t^\rho_{\alpha\dot\alpha}$ as in Enclosure
§1. The minus is the gauge minus in Chain (2) and
$\bar q_N\to1$. The terms (8)–(10) of Enclosure vanish
in these units. The two-shell test of Modulus §2 gives a
nonzero right side for some choices. Thus even at the fixed
physical scale the two allocations have separate quantitative
checks with the original velocities.
