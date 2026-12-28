import XuGap.ChargeFamily
import XuGap.ChartMotion

/-!
# Supervariation of the restored field in physical units
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {b c : ℝ}
variable {S} {m : ℕ} {D Q : ℝ → H →L[ℂ] H} {C : ℝ}

theorem BandFamily.variation (a : BandFamily S Q)
    (h : CoherentSlice S physicalUnit D) :
    CoherentSlice S physicalUnit (variationSlice Q D) := by
  intro b c hb hc
  have hh : compressed (S.cut b) (D c) = D b := by
    simpa only [physicalUnit,mul_one] using h hb hc
  simp only [physicalUnit,mul_one,variationSlice]
  rw [commute_variation (a.comm hb (hb.trans_le hc)).symm,← hh]
  change rotatedAction _ false _ = rotatedAction _ false _
  simp only [rotatedAction,LinearMap.smul_apply,gradedAction_even,compressed]
  have hr : Q c * S.cut b = Q b * S.cut b := (a.right hb hc).trans (a.right hb le_rfl).symm
  have hl : S.cut b * Q c = S.cut b * Q b := (a.left hb hc).trans (a.left hb le_rfl).symm
  rw [← mul_assoc (Q c),← mul_assoc (Q c),hr,mul_assoc _ (S.cut b) (Q c),hl]
  simp only [mul_assoc]

theorem SliceGrowth.variation (a : SliceGrowth D m C)
    (h : ∀ b : ℝ, 0 < b → ‖Q b‖ ≤ 2*Real.sqrt b) :
    SliceGrowth (variationSlice Q D) (m+1) (4*C) := by
  have hp := a.nonneg
  refine ⟨by positivity,fun j => ?_⟩
  have hs : 1 ≤ 1+(j:ℝ) := by simp
  have ht : Real.sqrt (1+(j:ℝ)) ≤ 1+j := (Real.sqrt_le_iff).mpr ⟨by linarith,by nlinarith⟩
  have hq := (h (1+j) (by positivity)).trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  refine (rotated_norm (Q _) (D _) false).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2)) (a.poly j)
    (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [pow_succ]
  ring

#print axioms XuGap.BandFamily.variation
#print axioms XuGap.SliceGrowth.variation

end XuGap
