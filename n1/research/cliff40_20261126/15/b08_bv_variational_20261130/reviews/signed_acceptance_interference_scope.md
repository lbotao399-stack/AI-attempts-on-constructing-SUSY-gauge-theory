# Distinct analytic scope review of the complete trial interference

30 November 2026. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/signed_acceptance`.
Reviewed author: ChatGPT, GPT-6 Astra Pro, `/root/staple_tensor_extension`.
Input PR #239: `dd7e11c123c06a6d04a54d472648f33054741565`;
tree `5c256ff2f6a82e277b54bfe3851b45d70871029d`.

**Decision: the complete interference identities and the stated
scalar-potential obstruction pass at their declared scope.** This is
a distinct internal AI analytic review. I did not contribute the
interference derivation or the clover obstruction. During review I
requested alignment with the explicit trial coefficient and clarified
that the early contact cancellation belongs to the quadratic direction.

The coordinator contributed the proposal and check of the complete
contracted defect. The coordinator's separate exact calculation is
therefore a contributor's calculation review. This note supplies the
noncontributor analytic scope review. It introduces zero primary
groups, zero diagnostic groups and zero replay programs. It does not
certify this reviewer's separate signed-search component.

## 1. Complete transfer powers and the contact that cancels

I checked the three terms of the exact direction
\(H_a-T_{\chi^E_a}=e^{-80N^3}[T,[T,T_{\chi^E_a}]]\)
before taking the thermal difference. Their coefficients are
\(1,-2,1\), with complete-mark arc powers

\[
(N-t,t-2),\qquad(N-t-1,t-1),\qquad(N-t-2,t).
\]

Opening the two original marks adds four transfer factors; all three
traces have total power \(N+2\). The centered derivative gives

\[
\begin{array}{c|rrrr}
\text{separation}&t-1&t&t+2&t+3\\ \hline
\text{coefficient}&1/2&-1&1&-1/2
\end{array}
\]

with the exact factor \(e^{-80N^3}/(N^3Z_N)\). Neither the
coupling nor the physical partition is changed to an \(N+2\)
regulator. Every physical state and common momentum is retained.

The full real trace is the sum of the two orders after division by
two. Adding and subtracting the complete source product within each
order gives exactly the two propagated commutators in equation (5)
of the proof. Cyclicity makes the remaining contact proportional to
the same \(T^{N+2}\) trace at all three separations. Its coefficient
is \(1-2+1=0\). This removes that traced contact from the quadratic
direction before the centered derivative. The unfiltered electric
part of the full trial retains its contact until the centered
derivative, as the final text states. No canonical scalar, quadratic
or cubic contact is removed from an individual source operator.

## 2. Exact Haar derivative and Wilson sinh normalization

In the original electric anticommutator, expanding the derivative
retains both the derivative of the entire \(vF_m^{\mathrm{can}}[\lambda]\)
coefficient and twice that coefficient times the subsequent
derivative. Integrating the former by parts against both full scalar
kernels leaves exactly

\[
D_{i,U}^{\,j}\log K(U,V)-D_{i,U}^{\,j}\log K(W,U).
\]

The outgoing left derivative and incoming right derivative then
give, after division by the original \(\beta_N\),

\[
-\frac12\operatorname{tr}_{\mathbf2}\!\left[T_j
\left(V_eU_e^{-1}+U_eW_e^{-1}
      +U_b^{-1}V_b+W_b^{-1}U_b\right)\right].
\]

I checked both kernel orientations directly from
\(K(U,V)=\prod_\ell e^{-\beta_N+
\beta_N\operatorname{tr}_{\mathbf2}(U_\ell^{-1}V_\ell)/2}\).
The two derivatives subtract, and all four original temporal-clover
terms occur. The full matrix-valued source retains its original
order throughout integration by parts. In particular this operation
does not first discard its density or source derivative.

In the common auxiliary history of length \(N+2\), the center
change acts on spatial slices \(1,N+1\). The changed temporal
plaquettes lie on starts \(N,N+1,0,1\), giving
\(4\cdot3N^3=12N^3\) plaquettes. Every adjoint transport, temporal
link and antiperiodic seam sign is unchanged. All four electric
leaves at zero reverse, whereas all four magnetic insertions at
\(t-1,t,t+2,t+3\) are unchanged. The complete Berezin source
coefficient is therefore odd under this same change.

For those four complete temporal slabs the averaging factor is
exactly

\[
\frac12\left[
e^{-12\beta_NN^3+\beta_N\sum_p x_p}
-e^{-12\beta_NN^3-\beta_N\sum_p x_p}\right]
=e^{-12\beta_NN^3}\sinh\!\left(\beta_N\sum_p x_p\right).
\]

All other plaquettes keep their displayed original Wilson factors.
There is no further factor of one half and no replacement by the
absolute value of the sinh. The overall trial factor remains
\(e^{-80N^3}/(N^3Z_N)\). This is an identity inside the full odd-source
integral; it supplies neither a pointwise positive weight nor a
sign for that integral. The Majorana source remains its complete
Pfaffian polynomial on every singular chart.

## 3. Complete clover obstruction and its exact limits

For the proposed twice differentiable real scalar multiplication
\(f\), both orders of the electric anticommutator give the exact
coefficient \(2D_i^jf/\beta_N\). Every multiplication/contact term
commutes with \(f\); the full source itself has not been simplified.
The Clifford identity in equation (12), together with the complete
four-spinor source metric

\[
2\sum_i h_i^TB_m^{-1}h_i I
\succeq\frac{2}{m+7}\sum_i\|h_i\|^2 I,
\]

then makes equation (14) a necessary coefficient identity on all
original sites and colors. The positive lower metric is used only
for this injectivity implication, not as a physical thermal lower
margin.

Distinct link directions commute under the two endpoint derivatives,
including at different sites. I checked the four oriented clover
paths with the original normalization
\(F_{kl}=\tfrac18\sum(U_p-U_p^{-1})\). Each linearized oriented
edge has coefficient \(\pm1/4\). Combining all leaves with both
endpoint phases gives the entire Fourier expression in equation
(15). Exchanging the two site labels also reverses the Fourier
argument. Their difference is precisely

\[
i\delta_{cd}\sum_k\epsilon_{ikj}
(\cos p_j-\cos p_i)\sin p_k.
\]

At \(p=(2\pi/3,0,2\pi/3)\), all four nonzero spatial entries
have squared modulus \(27/16\); contraction of the full color
identity gives

\[
3\cdot4\cdot\frac{27}{16}=\frac{81}{4}.
\]

For the complete momentum sum, each of the six ordered distinct
direction pairs contributes
\(\langle(\cos p_j-\cos p_i)^2\rangle=1\) and
\(\langle\sin^2p_k\rangle=1/2\). Their product with all three
colors gives

\[
6\cdot3\cdot\frac12\,N^3=9N^3.
\]

The nonconstant frequencies have magnitude at most two, so this
sum has no alias at an original allowed period. These are the
unscaled clover mixed-derivative tensor norms. Restoring the common
factor in the required scalar-potential gradient multiplies their
squares by \(\beta_N^2/4>0\), preserving the contradiction.

Thus the specified scalar multiplication commutator identity and
its negative are impossible even near the identity link field.
The result does not exclude another operator identity, a successful
polynomial trial, or an actual positive integrated comparison.
Neither \(81/4\) nor \(9N^3\) is a thermal norm or a physical
source-center evaluation.

## 4. Acceptance scope and frozen evidence

The full signed interference remains unevaluated. Both propagated
commutators, the electric and magnetic marks, all source/density/
Wilson/cubic contacts, both thermal arcs, every common-momentum
state, and the independent histories of products remain. The actual
\(N^3Z_Nc_2(t)\), the original \(P,\widehat\delta\), the mass
window and \(\beta_N=4\log N\) are unchanged.

No positive variational excess, actual signed numerator bracket,
determinant margin on the possible-zero set, or original admissible
small-ratio sequence follows. No completion credit is awarded;
the reviewed score remains \(1011/25=40.44\). Ward and ledger
remain unchanged.

I independently hashed all eight complete input copies and matched
their lengths and Git blobs to the freshly fetched, complete PR #239
tree. I read and bound the full author receipt, including its one
declared primary group and zero physical-center evaluations. This
scope review adds no numerical replay.


### Four final author-file bindings

| File in the packet | Bytes | SHA256 |
| --- | ---: | --- |
| [interference/complete_filtered_signed_interference.md](../interference/complete_filtered_signed_interference.md) | 16530 | cb6359b4ead7eace75145afecd648b5fd0aec5c439ff2b81385fcd10555319f7 |
| [interference/verify_complete_filtered_signed_interference.py](../interference/verify_complete_filtered_signed_interference.py) | 18143 | 1c351673c5f02715a64b90b4cc195c12adfc6b0c93589c6844d960d1ad185793 |
| [interference/source_provenance.json](../interference/source_provenance.json) | 3964 | 33b0834cf310b761de88c01da02813d3c9170ccdb8a981ba87d5833b6ba4c5ad |
| [interference/complete_filtered_signed_interference_receipt.json](../interference/complete_filtered_signed_interference_receipt.json) | 31835 | 5f582938a8058620d26dba46afc4d3f0f98179287fd875c9612b0a3ad21870e4 |

### Complete original source pins at the input commit

| Complete local input | Original repository path | Git blob | Bytes |
| --- | --- | --- | ---: |
| [inputs/source_transfer_theorem.md](../interference/inputs/source_transfer_theorem.md) | n1/research/cliff40_20261126/15/b08_actual_admissibility_20261128/relative/sources/source_transfer_theorem.md | 75324f1cb1179284b54652d2eb2dc8f16e2087a5 | 23939 |
| [inputs/complete_temporal_clover_commutator.md](../interference/inputs/complete_temporal_clover_commutator.md) | n1/research/cliff40_20261126/15/b08_physical_sign_search_20261128/acceptance/complete_temporal_clover_commutator.md | 09eee1a790650358b7e953f08e343f08bb44705a | 18900 |
| [inputs/current_and_ward.md](../interference/inputs/current_and_ward.md) | n1/research/cliff40_20261126/15/b08_bv_momentum_gram_20261129/signed/inputs/current_and_ward.md | 05529a8a27a14f7d99d927dc5f1daac5a51e85f5 | 17273 |
| [inputs/exact_full_density_electric_car.md](../interference/inputs/exact_full_density_electric_car.md) | n1/research/cliff40_20261126/15/b08_bv_coherent_boundary_20261129/normalization/exact_full_density_electric_car.md | 3eff2221a25d34ffaae07e71022a7518de9c9c62 | 15154 |
| [inputs/complete_electric_magnetic_contact.md](../interference/inputs/complete_electric_magnetic_contact.md) | n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/thermal/complete_electric_magnetic_contact.md | 173d8b833dfeac8cef68ab5a4bd2b8d35d6a55e5 | 19453 |
| [inputs/complete_integrated_electric_row_bound.md](../interference/inputs/complete_integrated_electric_row_bound.md) | n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/electric/complete_integrated_electric_row_bound.md | dc04d453e8816a3b6be58b3c822d54a7319eec12 | 13443 |
| [inputs/full_density_propagated_commutators.md](../interference/inputs/full_density_propagated_commutators.md) | n1/research/cliff40_20261126/15/b08_bv_two_gap_20261129/commutator/full_density_propagated_commutators.md | ca97373e724a2bead27d964a000bae8f461e9b54 | 15165 |
| [inputs/complete_electric_center_pairing.md](../interference/inputs/complete_electric_center_pairing.md) | n1/research/cliff40_20261126/15/b08_bv_electric_origin_20261129/analytic/complete_electric_center_pairing.md | 6ca07ffd19a308d14637bfd7921bd9e8ea2bea24 | 17246 |
