import OriginalActualOwnerMismatchDefectPrice851
import OriginalActualFlatMismatchSource851

/-! Actual weak (10.13) mismatch: uncut flat cancellation first, then
the true truncated/transported current rows, quadratic Taylor error
in the physical fine+noise/coarse vectors and first-order row error.
No absolute sum of the separately nonzero flat terms. -/
namespace XuGap.ActualUnaffectedMismatch851
open ActualSixPhysicalRows851
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq C]
variable (D:Rows F B C K)

omit [Fintype C] [Fintype K] [DecidableEq C] in
theorem mismatchCoordinate (M0:Matrix (InputRow F B) (CC C) ℝ)
    (e0:InputRow F B→ℝ)(c0:CC C→ℝ)(E0 Er Ec P R:ℝ)
    (hE:0≤E0)(hEr:0≤Er)(_hP:0≤P)(_hR:0≤R)
    (q:CC C)(hZero:(M0ᵀ *ᵥ e0) q=c0 q)
    (hOld:∀ i:InputRow F B,|e0 i|≤E0)
    (hErr:∀ i:InputRow F B,|eAll D i-e0 i|≤Er)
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
        simp only [abs_mul]
        exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hErr i) (abs_nonneg _))
      _≤_:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hRow hEr
  rw [hEq]
  calc
    _≤ |(∑ i:InputRow F B,(D.M i q-M0 i q)*e0 i)+(∑ i:InputRow F B,D.M i q*(eAll D i-e0 i))|+|D.coarse q-c0 q|:=by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    _≤ _:=by
      refine add_le_add ?_ hCoarse
      exact (abs_add_le _ _).trans (add_le_add hA hB)

omit [Fintype C] [Fintype K] [DecidableEq C] in
/-- The actual carry multiplies the small mismatch on each of six
physical slots of one unaffected anchor; no strong-field estimate here. -/
theorem unaffectedMismatchEnergy (V E:ℝ)(hV:0≤V)(hCarry:∀ q:CC C,|carry D q|≤V)
    (q:C)(hSmall:∀ i:Fin 2,∀ c:Fin 3,|(D.Mᵀ *ᵥ eAll D) (q,i,c)-D.coarse (q,i,c)|≤E):
    |mismatchEnergy D q|≤6*V*E:=by
  unfold mismatchEnergy
  calc
    _≤∑ i:Fin 2,|∑ c:Fin 3,carry D (q,i,c)*((D.Mᵀ *ᵥ eAll D) (q,i,c)-D.coarse (q,i,c))|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ i:Fin 2,∑ c:Fin 3,V*E:=by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul]
      exact mul_le_mul (hCarry _) (hSmall i c) (abs_nonneg _) hV
    _=_:=by simp [Finset.sum_const,nsmul_eq_mul]; ring

end
end XuGap.ActualUnaffectedMismatch851
#print axioms XuGap.ActualUnaffectedMismatch851.mismatchCoordinate
#print axioms XuGap.ActualUnaffectedMismatch851.unaffectedMismatchEnergy
