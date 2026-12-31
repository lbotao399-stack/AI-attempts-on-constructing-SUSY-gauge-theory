# Actual original undivided physical fieldWord equivariance on all-AP finite regulator

Exact donor: original native `ActualFiniteSU2OverlapU01.lean` defines `orderedWord N k A f` as original full ordered permutation sum of all k source rows and r=(N−k)/2 matrix factors, divided by 2^r r!, zero if k>N or invalid parity, with the separate N=0 convention. `fieldWord U m k f` is this exact orderedWord with original majoranaMatrix and true slotOrder, not an inverse formula. Existing `SeaTranslations.Symmetry` (Translation, MirrorWilson, SwapWilson) gives physical original Haar, gauge density and literal Wilson covariance; `Series.massive_move` and `Orientation` supply exact charge congruence and determinant one on every physical U, without nonzero vacuum admission.

## 1. Exact finite mixed alternating identity, including zero Pfaffians

Let T be any N×N complex matrix; index the actual columns by physical ordered slot order. Put f'_j=f_j T (row times T) and A'=Tᵗ A T. For every N,k with actual definition (including invalid k and zero N),
orderedWord(N,k,A',f') = det(T) orderedWord(N,k,A,f).
Proof when N>0 and valid k: define
B(v_0,…,v_{N−1})=∏_{j<k} f_j(v_j) ∏_{a<r} A(v_{k+2a},v_{k+2a+1}).
This is multilinear because every vector occurs exactly once. Antisymmetrize over every true slot permutation, divide by the original 2^r r!, and evaluate on columns of T: this IS the original finite sum, with same ordered k row slots and A pair slots. Alternating top-degree form transforms by determinant (expand each column in the same ordered standard basis, kill repeated basis labels, surviving permutations det). The N=0 convention and invalid k both match exactly, no positivity or inverse assumption. No extra k! or source sign; leftSourceCoefficient has one existing fixed (−1)^{k(k−1)/2} and obeys the same identity.

## 2. Literal original physical symmetry

For each actual generator g let V=g.basis.V and T=orderedMatrix(star V), as in SeaTranslations.Orientation.change_pf. The exact native PreservesCharge identity (star V)^T charge = charge V and actual massive_move show majoranaMatrix(g.move U,m) = (star V)^T majoranaMatrix(U,m) star V. OrderedMatrix preserves product and transpose. Actual Orientation.orientation_one proves det(T)=1 by comparing the unchanged charge matrix's nonzero physical reference Pfaffian; therefore not merely a determinant sign convention. Thus for any true rows whose values transform on the SAME actual U to the corresponding fT, the full original fieldWord on transformed U equals the fieldWord on U. This proves pointwise equality including singular original fields, not a Wick inverse or a rank approximation.

The same actual harmonic/chord marker count is invariant for translation, reflection and coordinate exchange (native source candidates ActualOldNativeSharpGeneratorCount432 and ActualU01SharpNativeVacuumTranslation432). Combined with literal existing Haar and physical gaugeDensity symmetry, all such genuine transformed source numerator and full vacuum denominator obey exact equality for every complex external marker w, not just real nonzero; normalization where the genuine denominator is nonzero. The source row transformation is a numerical receipt to verify for each actual row family. The source map q(U) is not generally invariant: one must transform its ordered rows by T using the exact actual coordinate/seam/spin/gauge conventions. Distinct physical ordered words preserve their actual insertion arrangement, not an arbitrary choice of f.

## 3. Limits

This gives the finite physical undivided-polynomial pointwise algebra source needed for actual signed reading covariance; native full mixed alternating proof still to implement and replay. Actual complete selected Lifts/Inverse normalized fit covariance, local counterterm/contact sectors and full original marked all-depth source supplier remain distinct. No proof of uniform denominator or continuum limit. No claim arbitrary fixed q is invariant without transforming its rows. No dependence on the author's doubled projected law.
