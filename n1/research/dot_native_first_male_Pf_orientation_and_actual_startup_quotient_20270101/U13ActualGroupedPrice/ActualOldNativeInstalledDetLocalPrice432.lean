import ActualOldNativeInstalledDetLocalL1432
import ActualOldNativeSameWindowResolventPrice432
/-! Exact physical local determinant price on the actual same
midpoint window. The finite stage positive floor is explicit;
the absolute matrix difference is between actual selected and
same-tag reference matrices, not independently fitted data. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col" => Link N.val×Fin 3
theorem actualOldNativeDetLocalDiagDiffPrice432
    (L:ℕ)(r:ℝ)(A Aflat:Matrix Col Col ℝ)(m:ℝ)(hm:0<m)
    (hA:(A-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hF:(Aflat-m•(1:Matrix Col Col ℝ)).PosSemidef)(q:Col):
    |∫u:ℝ in Ioi 0,actualOldNativeDetWindowResolventDiag432 L r Aflat u q-
      actualOldNativeDetWindowResolventDiag432 L r A u q|≤
        (∑i:actualOldNativeDetWindowPatch432 L r q,∑j:actualOldNativeDetWindowPatch432 L r q,
          |(A-Aflat) i.val j.val|)/m:=by
  classical
  let P:=actualOldNativeDetWindowPatch432 L r q
  let e:P↪Col:=⟨Subtype.val,Subtype.val_injective⟩
  let q0:P:=⟨q,actualOldNativeDetWindowCenter432 L r q⟩
  have hpA:=actualOldNativePrincipalFloor432 A e m hA
  have hpF:=actualOldNativePrincipalFloor432 Aflat e m hF
  have h:=actualOldNativeSameWindowResolventIntegralPrice432
    (Aflat.submatrix e e) (A.submatrix e e) m hm hpF hpA q0 q0
  have hEq:(fun u:ℝ=>actualOldNativeDetWindowResolventDiag432 L r Aflat u q-
      actualOldNativeDetWindowResolventDiag432 L r A u q)=
      (fun u:ℝ=>((Aflat.submatrix e e+u•(1:Matrix P P ℝ))⁻¹-
        (A.submatrix e e+u•(1:Matrix P P ℝ))⁻¹) q0 q0):=by
    funext u
    unfold actualOldNativeDetWindowResolventDiag432
    change (((Aflat+u•(1:Matrix Col Col ℝ)).submatrix e e)⁻¹) q0 q0-
        (((A+u•(1:Matrix Col Col ℝ)).submatrix e e)⁻¹) q0 q0=_
    have he (D:Matrix Col Col ℝ):(D+u•(1:Matrix Col Col ℝ)).submatrix e e=
        D.submatrix e e+u•(1:Matrix P P ℝ):=by
      change D.submatrix e e+u•((1:Matrix Col Col ℝ).submatrix e e)=_
      rw [Matrix.submatrix_one e e.injective]
    rw [he,he]
    rfl
  rwa [hEq]
theorem actualOldNativeDetLocalPairPrice432
    (L:ℕ)(r:ℝ)(A Aflat:Matrix Col Col ℝ)(m:ℝ)(hm:0<m)
    (hA:(A-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hF:(Aflat-m•(1:Matrix Col Col ℝ)).PosSemidef)(e:Link N.val):
    |actualOldNativeDetLocalPairNegativeLog432 L r A Aflat e| ≤
    ∑c:Fin 3,(1/2:ℝ)*
      ((∑i:actualOldNativeDetWindowPatch432 L r (e,c),
        ∑j:actualOldNativeDetWindowPatch432 L r (e,c),|(A-Aflat) i.val j.val|)/m):=by
  unfold actualOldNativeDetLocalPairNegativeLog432
  calc
    |∑c:Fin 3,(1/2:ℝ)*∫u:ℝ in Ioi 0,actualOldNativeDetWindowResolventDiag432 L r Aflat u (e,c)-actualOldNativeDetWindowResolventDiag432 L r A u (e,c)|≤∑c:Fin 3,|(1/2:ℝ)*∫u:ℝ in Ioi 0,
      actualOldNativeDetWindowResolventDiag432 L r Aflat u (e,c)-
        actualOldNativeDetWindowResolventDiag432 L r A u (e,c)|:=Finset.abs_sum_le_sum_abs ..
    _≤_:=Finset.sum_le_sum (fun c _=>by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
      exact mul_le_mul_of_nonneg_left (actualOldNativeDetLocalDiagDiffPrice432 L r A Aflat m hm hA hF (e,c)) (by norm_num))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetLocalDiagDiffPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetLocalPairPrice432
