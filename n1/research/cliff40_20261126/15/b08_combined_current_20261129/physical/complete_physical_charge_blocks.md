# Exact gauge-charge blocks of the complete linked insertion

29 November 2026, UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/combined_physical`.
Task cliff40-15, original Wilson--Majorana B08.3.
Input PR 216, `81a376f2a912e78a72fd602c28aadc750c7754f8`,
tree `93b621f0eaaa8e0d330b322ed5701828dfa9018e`.
The separate mass lane PR 215 is not imported or modified.

The actual two-commutator mark admits the exact physical-block
identities (4)--(5). They retain a fundamental charge at each end of
the selected link between the commutators, and an adjoint charge at
the original gluino site between the traced commutators and the
ordered source. The two source orders require different proofs:
for the creator order the unwanted spin-three-halves component is
removed only by the complete physical output contraction.

This is a reduction of the actual fully integrated operator. It does
not bound its signed pairing by the complete current. The magnetic
complement, original arcs, source assembly and denominator are unchanged.

## 1. Original gauge average and its exact charge selection

Keep the original domain

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad\beta\ge4,\qquad\beta_N=4\log N.
\tag{1}
\]

The notation `G(h)` is the unitary action of all time-independent
spatial gauge transformations in [2, Section 5, equation (21)].
The measure in every displayed `dh` integral is the normalized Haar
measure over one copy of SU(2) at **every original spatial site**.
It acts on all spatial gauge coordinates and all original fermion
occupations. Thus

\[
\int\!\mathrm dh\,G(h)
\tag{2a}
\]

is exactly the orthogonal projection onto the original physical
subspace; it is not a new boundary condition. The character convention
is the inherited highest-weight convention in [2]: `chi_n` has
dimension `n+1` and spin `n/2`. In particular, `chi_1` is the
fundamental character and `chi_2` the adjoint character. Character
orthogonality gives the following exact orthogonal projections:

\[
\begin{aligned}
&3\int\!\mathrm dh\,\chi_2(h_x)G(h),\\
&4\int\!\mathrm dh\,
  \chi_1(h_x)\chi_1(h_{x+e_i})G(h),\\
&4\int\!\mathrm dh\,
  \chi_1(h_{x-e_i})\chi_1(h_x)G(h).
\end{aligned}
\tag{2b}
\]

The first selects spin one at `x`, and the trivial representation
at every other site. The second selects spin one half at `x` and
`x+e_i`, and the trivial representation elsewhere. The third has
the corresponding incoming endpoints `x-e_i,x`. Each projection
retains the **entire multiplicity space**, including every original
gauge representation and every original Fock state in that charge
sector. The factors three and four are representation dimensions;
there is no unmarked thermal normalization in (2).

For a proof, decompose the unitary compact-group representation into
its irreducible representations with their full multiplicities.
The integral of an irreducible representation against its character,
multiplied by its dimension, is its identity. The integral against
every different irreducible character is zero. Apply this separately
at each of the original sites. The characters are real for SU(2), so
no omitted conjugation changes (2). This argument also proves
selfadjointness and idempotence. It is an operator statement, not a
positivity assumption on the signed physical source functional.

The full original

\[
T=(vF_m^{\mathrm{can}})^{1/2}K(vF_m^{\mathrm{can}})^{1/2}
\tag{3}
\]

commutes with `G(h)` and with every integral in (2). So do the
complete multiplication density and both of its half powers. All
transfer factors below remain the full kinematic transfer. Formula
(2) selects a gauge-charge block where specified; it never replaces
the middle transfer by its physical restriction.
The filters have operator norm one. At each fixed original finite
volume the inherited ordered source rows are bounded and the
positive transfer is trace class [1, equations (3)--(4); 2, Section 5].
All the displayed thermal products are therefore well defined.
No inverse of a thermal transfer eigenvalue is used.

## 2. Annihilator order, both original bond orientations

Use the original bonds `e=(x,i)` and `b=(x-e_i,i)` from [1]. The
subscript `b` on a canonical source is instead its unchanged canonical
spinor position. For every original site, direction, color and source
spinor, the following is an exact equality of physical-to-physical
operator blocks:

\[
\begin{aligned}
&\left(\int\!\mathrm dh\,G(h)\right)
(vF_m^{\mathrm{can}})^{1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{-1/2}
\operatorname{tr}_{\mathbf2}\!\left[T_j\left\{
[U_e,T][T,U_e^{-1}]-[U_b^{-1},T][T,U_b]
\right\}\right]
\left(\int\!\mathrm dh\,G(h)\right)\\
&=\left(\int\!\mathrm dh\,G(h)\right)
(vF_m^{\mathrm{can}})^{1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{-1/2}
\left(3\int\!\mathrm dh\,\chi_2(h_x)G(h)\right)\\
&\quad\cdot\operatorname{tr}_{\mathbf2}\!\left[T_j\left\{
[U_e,T]
\left(4\int\!\mathrm dh\,
\chi_1(h_x)\chi_1(h_{x+e_i})G(h)\right)[T,U_e^{-1}]
\right.\right.\\
&\hspace{48mm}\left.\left.
-[U_b^{-1},T]
\left(4\int\!\mathrm dh\,
\chi_1(h_{x-e_i})\chi_1(h_x)G(h)\right)[T,U_b]
\right\}\right]
\left(\int\!\mathrm dh\,G(h)\right).
\end{aligned}
\tag{4}
\]

Each group integral acts on the kinematic gauge-and-fermion space
and as the identity on the retained auxiliary fundamental color
space. No fundamental entry is removed from the trace.

To prove (4), start on the right with a physical vector. The matrix
entries of `U_e^{-1}` transform as a fundamental representation at
each of its two distinct endpoints. They are invariant under every
other local gauge transformation. Since `T` commutes with the gauge
action, `[T,U_e^{-1}]` has exactly the same endpoint charges.
The outgoing fundamental-pair projection in (4) therefore acts as
the identity on this vector. The incoming statement for `[T,U_b]`
uses the two incoming endpoints and is identical as a representation
statement, without identifying the two link orders.

The full matrix `[U_e,T][T,U_e^{-1}]` transforms by conjugation
at `x`; its other endpoint charge is contracted. Tracing it against
the original `T_j` removes the color scalar and leaves a complete
adjoint vector at `x`. The same statement holds for
`[U_b^{-1},T][T,U_b]`, with its displayed incoming order and sign.
Consequently the adjoint projection in (4) acts as the identity
after the traced pair. Finally the ordered row
`(vF_m^can)^(1/2)c_b^j(x)(vF_m^can)^(-1/2)` transforms as an
adjoint row at `x`. Its original color contraction returns to the
physical block. No row has moved through `T` or through the density.
This proves (4), including its source and both orientations.

The outer physical projections make the equality meaningful even
before the individual color terms are assembled. After the original
color, Clifford and site sums are assembled, the entire operator is
gauge invariant, so these outer projections are its actual physical
restriction, not an alteration of its physical matrix elements.

## 3. Creator order: the physical output must be retained

The exact other coherent order is

\[
\begin{aligned}
&\left(\int\!\mathrm dh\,G(h)\right)
\operatorname{tr}_{\mathbf2}\!\left[T_j\left\{
[U_e,T][T,U_e^{-1}]-[U_b^{-1},T][T,U_b]
\right\}\right]
(vF_m^{\mathrm{can}})^{-1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{1/2}
\left(\int\!\mathrm dh\,G(h)\right)\\
&=\left(\int\!\mathrm dh\,G(h)\right)
\operatorname{tr}_{\mathbf2}\!\left[T_j\left\{
[U_e,T]
\left(4\int\!\mathrm dh\,
\chi_1(h_x)\chi_1(h_{x+e_i})G(h)\right)[T,U_e^{-1}]
\right.\right.\\
&\hspace{48mm}\left.\left.
-[U_b^{-1},T]
\left(4\int\!\mathrm dh\,
\chi_1(h_{x-e_i})\chi_1(h_x)G(h)\right)[T,U_b]
\right\}\right]\\
&\quad\cdot\left(3\int\!\mathrm dh\,\chi_2(h_x)G(h)\right)
(vF_m^{\mathrm{can}})^{-1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{1/2}
\left(\int\!\mathrm dh\,G(h)\right).
\end{aligned}
\tag{5}
\]

This is not proved by claiming that the right commutator preserves
the fundamental-pair channel after acting on the creator source.
For an individual original color constituent, the creator first
makes an adjoint charge at `x`. A subsequent fundamental link at
this site permits

\[
\mathbf2\otimes\mathbf3=\mathbf2\oplus\mathbf4,
\qquad
\chi_1\chi_2=\chi_1+\chi_3.
\tag{6}
\]

Here the four-dimensional representation has spin three halves.
It is a real possible intermediate component before the complete
physical output is taken. The corresponding outgoing charge
projection, if the other endpoint is fundamental, is explicitly

\[
8\int\!\mathrm dh\,
\chi_3(h_x)\chi_1(h_{x+e_i})G(h).
\tag{7}
\]

It cannot be deleted as an unrestricted identity for the vector
obtained after the right commutator.

For the exact proof of (5), take the adjoint of (4). All group
integrals in (2) are selfadjoint, and

\[
\begin{aligned}
\bigl[(vF_m^{\mathrm{can}})^{1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{-1/2}\bigr]^\dagger
&=(vF_m^{\mathrm{can}})^{-1/2}c_b^{j\dagger}(x)
(vF_m^{\mathrm{can}})^{1/2},\\
[U_e,T]^\dagger&=[T,U_e^{-1}],\\
[T,U_e^{-1}]^\dagger&=[U_e,T],\\
T_j^\dagger&=-T_j.
\end{aligned}
\tag{8}
\]

The analogous incoming identities use `U_b^{-1},U_b` in their
original positions. Taking the auxiliary color trace of an adjoint
moves the fixed numerical `T_j^dagger` back to the front of that
auxiliary trace; it does not cycle any charged kinematic operator
through a physical trace. The same minus sign from `T_j^dagger`
occurs on both sides and cancels. The left outer physical projection
survives this adjoint calculation and gives exactly (5).

Equivalently, at the final left commutator a fundamental link can
return to a physical output only from a fundamental input at both
endpoints. Spin three halves tensored with spin one half has spins
one and two, and no singlet. Thus (7) contributes zero **after the
left physical output projection**, although it need not be zero at
the intermediate step. This agrees with the adjoint proof and
explains the precise scope of the selection in (5).

## 4. Which transfer blocks the signed comparison actually couples

The two charge transitions in the annihilator order can be written
without introducing new block symbols. For the outgoing link,

\[
\begin{aligned}
&\left(3\int\!\mathrm dh\,\chi_2(h_x)G(h)\right)
[U_e,T]
\left(4\int\!\mathrm dh\,
\chi_1(h_x)\chi_1(h_{x+e_i})G(h)\right)\\
&=\left(3\int\!\mathrm dh\,\chi_2(h_x)G(h)\right)U_e
\left(4\int\!\mathrm dh\,
\chi_1(h_x)\chi_1(h_{x+e_i})G(h)\right)T\\
&\quad-T\left(3\int\!\mathrm dh\,\chi_2(h_x)G(h)\right)U_e
\left(4\int\!\mathrm dh\,
\chi_1(h_x)\chi_1(h_{x+e_i})G(h)\right),\\[1mm]
&\left(4\int\!\mathrm dh\,
\chi_1(h_x)\chi_1(h_{x+e_i})G(h)\right)
[T,U_e^{-1}]\left(\int\!\mathrm dh\,G(h)\right)\\
&=T\left(4\int\!\mathrm dh\,
\chi_1(h_x)\chi_1(h_{x+e_i})G(h)\right)
U_e^{-1}\left(\int\!\mathrm dh\,G(h)\right)\\
&\quad-\left(4\int\!\mathrm dh\,
\chi_1(h_x)\chi_1(h_{x+e_i})G(h)\right)
U_e^{-1}\left(\int\!\mathrm dh\,G(h)\right)T.
\end{aligned}
\tag{9}
\]

The first difference compares the transfer in the fundamental-pair
and adjoint sectors. The second compares the transfer in the
fundamental-pair and physical sectors. Their product, with the
ordered gluino row, is the relevant part of (4). The incoming link
uses its distinct endpoints and reversed link order in (4); the
creator order is the exact adjoint transition (5).

Although the uncontracted full-space operator
`[U_e,T][T,U_e^(-1)]` is positive, (9) connects an incoming physical
sector to an outgoing adjoint sector before the gluino contraction.
These are different transfer differences. There is no same-sector
positive square after that charged source contraction. Positivity
and gauge covariance of `T` supply no ordering of its spectra in
these different charge sectors. The strictly positive canonical
density is a matrix operator on the full Fock space; it does not
assert positivity of every matrix entry of a scalar kernel and
does not justify a scalar diamagnetic comparison.

Conversely, placing the physical projection (2a) between all charged
factors would give zero: an isolated fundamental link or adjoint
canonical row has no physical-to-physical block. That replacement
would remove the channels in (4)--(5), not establish a cancellation
of their full invariant product. No such replacement is made here.

The same selection also applies directly with the complete normalized
source **between** the two link commutators. For the outgoing term,
the exact physical block is

\[
\begin{aligned}
&\left(\int\!\mathrm dh\,G(h)\right)
\operatorname{tr}_{\mathbf2}\!\left[
T_j[U_e,T](vF_m^{\mathrm{can}})^{-1/2}
vF_m^{\mathrm{can}}[\lambda_b^j(x)]
(vF_m^{\mathrm{can}})^{-1/2}[T,U_e^{-1}]
\right]\left(\int\!\mathrm dh\,G(h)\right)\\
&=\left(\int\!\mathrm dh\,G(h)\right)
\operatorname{tr}_{\mathbf2}\!\left[
T_j[U_e,T]
\left(4\int\!\mathrm dh\,
\chi_1(h_x)\chi_1(h_{x+e_i})G(h)\right)
(vF_m^{\mathrm{can}})^{-1/2}
vF_m^{\mathrm{can}}[\lambda_b^j(x)]
(vF_m^{\mathrm{can}})^{-1/2}\right.\\
&\hspace{37mm}\left.\cdot
\left(4\int\!\mathrm dh\,
\chi_1(h_x)\chi_1(h_{x+e_i})G(h)\right)
[T,U_e^{-1}]\right]
\left(\int\!\mathrm dh\,G(h)\right).
\end{aligned}
\tag{9a}
\]

The right physical input selects the right fundamental-pair block;
the adjoint of that selection at the left physical output selects
the left block. This proves (9a) without moving the source. The
central normalized adjoint source can take a fundamental-pair
vector into a spin-three-halves component at `x`; its omission in
(9a) is justified only after this complete physical return, as in
Section 3. The incoming identity replaces `U_e` by `U_b^(-1)` and
uses the incoming endpoint filter in (2b), retaining the original
minus sign. Both original coherent source orders are inside the
unchanged `F_m^can[lambda_b^j(x)]` in (9a).

The [companion transfer calculation](../transfer/combined_source_contacts.md),
equations (1), (3)--(4) and (8), distinguishes the correctly
normalized central source from the boundary rows in (4)--(5) by
exact density commutators. Equation (9a) uses the central
normalization unchanged and introduces no additional remainder
into the exact full-source factorization. Replacing that central
source by the unchanged boundary row would require the identified
density contact. The charge selection neither makes that
replacement nor sets the contact to zero.

## 5. Original signed pairing and the remaining estimate

Insert (4) and (5) into the original annihilator and creator
constituents [1, equations (7d)--(7e)], keeping their `-1/2`, their
full `sum_(x,i,j)(gamma_0 gamma_i)_(ab)`, and the unchanged original
Majorana source dictionary. Include the complete magnetic term

\[
\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)T_{\chi_a^B}
\tag{10}
\]

from [1, equation (7a)]. This is an exact representation of the
**entire linked mark** at the original cut, after physical gauge
integration. The full density is present in every `T` and in both
ordered source rows. Its source derivatives and hence the matched
four-gluino force are unchanged. Character selection commutes with
the density; it does not remove any fermion mode or replace a joint
source coefficient by a product of separately mapped fields.

Because the complete current and the thermal arcs preserve the
physical subspace, the outer projections in (4)--(5) may be placed
at the actual ends of those words without changing any matrix
element. Every charged projection **inside** those words retains
its displayed position. Multiplying the entire linked mark on the
left by `T^((t-2)/2)` and on the right by
`T^((N-t-2)/2)` therefore preserves its signed pairing with the
complete original current. The opposite source placements and their
original factor one half are both retained. The denominator is still

\[
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2>0.
\tag{11}
\]

All electric/magnetic interference remains in (11) and in its mixed
pairing with the whole mark. Equations (4)--(9) do not estimate an
unmarked column or replace (11) by an unmarked partition function.
They apply at the point `beta_N=4 log N` without a coupling-window
average.

The remaining requirement is a signed estimate for the combined
charge transitions (9), with the ordered full source and (10),
against precisely (11). Neither a comparison between the charged
transfer blocks sufficient for this purpose nor an estimate of that
complete mixed pairing is established here. The inherited bound
`3/(8 log N)` for the scalar full-current subtraction does not bound
these transitions. No numerator sign, admissible tuned mass,
residual limit or scored acceptance leaf follows from this reduction.

## 6. Independent exact representation checks and limitations

`verify_complete_physical_charge_blocks.py` uses rational SU(2)
Haar moments to evaluate the fundamental and adjoint character
filters, their product at two independent endpoints, and both
components of `2 tensor 3`. It checks that the spin-three-halves
component is nonzero and has rank four before the final return,
and that the exact fundamental return intertwiner kills this
component. These checks test the nontrivial normalization and
source-order selection in (2), (6) and (7).

They are finite representation calculations used to audit the proof.
They are not a truncation of the full Wilson transfer, a physical
current computation, or execution of the interacting `N=36`
integral. The actual full-space assertions (4)--(5) are justified
by gauge covariance and the adjoint proof above. No claim of
nonzero integrated remainder, favorable sign, or relative decay is
inferred merely from a nonzero representation sector.

## Immutable inputs

1. PR 216 input: [whole linked two-step transfer](../../b08_multibond_linked_20261129/transfer/whole_linked_two_step_transfer.md),
   especially equations (7a)--(7f), (11)--(13), at
   `81a376f2a912e78a72fd602c28aadc750c7754f8`.
2. [Full source transfer theorem](../../b08_ordered_current_20261129/thermal/inputs/source_transfer_theorem.md),
   especially Sections 5--6 and the original `G(h)` notation;
   input blob `75324f1cb1179284b54652d2eb2dc8f16e2087a5`.
3. [Original current conventions](../../b08_ordered_current_20261129/physical/inputs/current_and_ward.md),
   including `T_j=-i sigma_j/2`, at the same PR 216 input.
