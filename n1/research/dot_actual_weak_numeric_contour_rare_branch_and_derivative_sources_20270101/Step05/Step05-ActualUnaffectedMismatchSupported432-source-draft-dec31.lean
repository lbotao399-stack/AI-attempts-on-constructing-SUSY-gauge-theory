import OriginalActualUnaffectedMismatch851

/-! Original unaffected mismatch receiver with only ACTUAL retained
column nonzero support requiring the Taylor remainder. Exterior raw
fields are arbitrary; the zero-extended flat vector is globally
bounded, not the raw eAll vector. -/
namespace XuGap.ActualUnaffectedMismatch851
open ActualSixPhysicalRows851
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq C]
variable (D:Rows F B C K)

theorem actualMismatchCoordinateSupported432
    (M0:Matrix (InputRow F B) (CC C) ℝ)
    (e0:InputRow F B→ℝ)(c0:CC C→ℝ)(E0 Er Ec P R:ℝ)
    (hE:0≤E0)(hEr:0≤Er)(hP:0≤P)(hR:0≤R)
    (q:CC C)(hZero:(M0ᵀ *ᵥ e0) q=c0 q)
    (hOld:∀ i:InputRow F B,|e0 i|≤E0)
    (hErr:∀ i:InputRow F B,D.M i q≠0→|eAll D i-e0 i|≤Er)
    (hCoarse:|D.coarse q-c0 q|≤Ec)
    (hChange:∑ i:InputRow F B,|D.M i q-M0 i q|≤P)
    (hRow:∑ i:InputRow F B,|D.M i q|≤R):
    |(D.Mᵀ *ᵥ eAll D) q-D.coarse q|≤P*E0+R*Er+Ec:=by
  have hEq:(D.Mᵀ *ᵥ eAll D) q-D.coarse q=
      (∑ i:InputRow F B,(D.M i q-M0 i q)*e0 i)+
      (∑ i:InputRow F B,D.M i q*(eAll D i-e0 i))-(D.coarse q-c0 q):=by
    unfold Matrix.mulVec dotProduct at hZero ⊢
    simp only [Matrix.transpose_apply] at hZero ⊢
    simp only [sub_mul,mul_sub,Finset.sum_sub_distrib]
    linarith only [hZero]
  have hA:|∑ i:InputRow F B,(D.M i q-M0 i q)*e0 i|≤P*E0:=by
    calc
      _≤∑ i:InputRow F B,|(D.M i q-M0 i q)*e0 i|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ i:InputRow F B,|D.M i q-M0 i q| * E0:=by
        simp only [abs_mul]
        exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hOld i) (abs_nonneg _))
      _≤_:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hChange hE
  have hB:|∑ i:InputRow F B,D.M i q*(eAll D i-e0 i)|≤R*Er:=by
    calc
      _≤∑ i:InputRow F B,|D.M i q*(eAll D i-e0 i)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ i:InputRow F B,|D.M i q| * Er:=by
        apply Finset.sum_le_sum
        intro i _
        by_cases hz:D.M i q=0
        · simp [hz]
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hErr i hz) (abs_nonneg _)
      _≤_:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hRow hEr
  rw [hEq]
  calc
    _≤ |(∑ i:InputRow F B,(D.M i q-M0 i q)*e0 i)+(∑ i:InputRow F B,D.M i q*(eAll D i-e0 i))|+|D.coarse q-c0 q|:=by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    _≤ _:=by
      refine add_le_add ?_ hCoarse
      exact (abs_add_le _ _).trans (add_le_add hA hB)

end
end XuGap.ActualUnaffectedMismatch851
#print axioms XuGap.ActualUnaffectedMismatch851.actualMismatchCoordinateSupported432
