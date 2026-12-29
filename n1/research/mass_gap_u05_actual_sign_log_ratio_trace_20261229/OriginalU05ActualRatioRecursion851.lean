import XuGap.OriginalU05LogPrimitive851
open Set Filter Topology MeasureTheory
namespace XuGap.NativeSchwartz
theorem originalU05ActualRatioRecursion851
    (rNew rOld κ e : ℝ → ℝ) (Vnew Vold A B x y b : ℝ)
    (hnew : 0 < Vnew) (hold : 0 < Vold) (hb : 0 ≤ b)
    (hA : A ≤ y) (hyx : y ≤ x) (hB : x ≤ B)
    (hratio : rNew x = rOld y)
    (hu : -(Real.log (rOld x))/Vold - (-(Real.log (rOld y))/Vold) =
      ∫ z in y..x, 4*κ z*e z)
    (hk : ∀ z ∈ Icc A B, 0 ≤ κ z ∧ κ z ≤ b)
    (hg : IntervalIntegrable (fun z => 4*κ z*e z) volume A B)
    (he : IntervalIntegrable (fun z => max (-e z) 0) volume A B) :
    -(Real.log (rNew x))/Vnew ≤
      (Vold/Vnew) * (-(Real.log (rOld x))/Vold + 4*b*(∫ z in A..B, max (-e z) 0)) := by
  have hsub : Icc y x ⊆ Icc A B := Icc_subset_Icc hA hB
  have hmono : ∀ z ∈ Icc y x, -(4*κ z*e z) ≤ 4*b*max (-e z) 0 := by
    intro z hz
    have hk' := hk z (hsub hz)
    calc
      -(4*κ z*e z) = 4*κ z*(-e z) := by ring
      _ ≤ (4*κ z)*max (-e z) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      _ ≤ 4*b*max (-e z) 0 := mul_le_mul_of_nonneg_right (by linarith) (le_max_right _ _)
  have hg' : IntervalIntegrable (fun z => 4*κ z*e z) volume y x :=
    hg.mono_set (by rw [uIcc_of_le (hA.trans (hyx.trans hB)),uIcc_of_le hyx]; exact hsub)
  have he' : IntervalIntegrable (fun z => max (-e z) 0) volume y x :=
    he.mono_set (by rw [uIcc_of_le (hA.trans (hyx.trans hB)),uIcc_of_le hyx]; exact hsub)
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hyx hg'.neg (he'.const_mul (4*b)) hmono
  change (∫ z in y..x, -(4*κ z*e z)) ≤ ∫ z in y..x, 4*b*max (-e z) 0 at hh
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at hh
  have hn : (∫ z in y..x, max (-e z) 0) ≤ ∫ z in A..B, max (-e z) 0 :=
    intervalIntegral.integral_mono_interval hA hyx hB (Eventually.of_forall fun z => le_max_right _ _) he
  have hb' := hh.trans (mul_le_mul_of_nonneg_left hn (by linarith))
  rw [hratio]
  calc
    -(Real.log (rOld y))/Vnew =
      (Vold/Vnew)*(-(Real.log (rOld y))/Vold)  := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hold.le hnew.le)
#print axioms originalU05ActualRatioRecursion851
end XuGap.NativeSchwartz
