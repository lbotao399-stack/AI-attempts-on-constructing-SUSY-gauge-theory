import Mathlib

/-! Division periods §3. The left edge uses real arguments only.
The whole closed strip maps strictly inside the open unit disk. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open Metric Complex.HadamardThreeLines

def stripArgument (z : ℂ) := (Complex.exp z + Complex.exp (-z)) / ((16:ℝ):ℂ)

theorem strip_interior {z : ℂ} (hz : z ∈ verticalClosedStrip 0 (Real.log 7)) :
    ‖stripArgument z‖ < 1 := by
  change z.re ∈ Icc 0 (Real.log 7) at hz
  have hu := Real.exp_le_exp.mpr hz.2
  rw [Real.exp_log (by norm_num)] at hu
  have hl := Real.exp_le_exp.mpr (neg_nonpos.mpr hz.1)
  rw [Real.exp_zero] at hl
  rw [stripArgument,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 16),div_lt_iff₀ (by norm_num)]
  refine (norm_add_le _ _).trans_lt ?_
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re]
  linarith only [hu,hl]

theorem strip_left {z : ℂ} (hz : z.re = 0) :
    ∃ y ∈ Icc (-(1/8):ℝ) (1/8), stripArgument z = (y:ℂ) := by
  refine ⟨Real.cos z.im/8,⟨?_,?_⟩,?_⟩
  · linarith only [Real.neg_one_le_cos z.im]
  · linarith only [Real.cos_le_one z.im]
  apply Complex.ext <;>
    simp only [stripArgument,Complex.div_ofReal_re,Complex.div_ofReal_im,
      Complex.add_re,Complex.add_im,Complex.exp_re,Complex.exp_im,
      Complex.neg_re,Complex.neg_im,hz,neg_zero,Real.exp_zero,Real.cos_neg,
      Real.sin_neg,Complex.ofReal_re,Complex.ofReal_im] <;> ring

theorem strip_right {t : ℝ} (hl : 1/8 ≤ t) (hu : t ≤ 1/4) :
    ∃ v ∈ Icc 0 (Real.log 4), stripArgument v = (t:ℂ) := by
  let f (x : ℝ) := (Real.exp x + Real.exp (-x))/16
  have h₀ : f 0 = 1/8 := by norm_num [f]
  have h₄ : f (Real.log 4) = 17/64 := by
    unfold f
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have ht : t ∈ Icc (f 0) (f (Real.log 4)) :=
    ⟨h₀.trans_le hl,by linarith only [hu,h₄]⟩
  have hf : ContinuousOn f (Icc 0 (Real.log 4)) := by unfold f; fun_prop
  obtain ⟨v,hv,rfl⟩ := intermediate_value_Icc (Real.log_nonneg (by norm_num)) hf ht
  exact ⟨v,hv,by simp only [stripArgument,f,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_exp,Complex.ofReal_neg]⟩

theorem strip_fraction :
    1/4 < 1 - Real.log 4 / Real.log 7 := by
  have he := Real.log_lt_log (by norm_num : 0 < (4:ℝ)^4)
      (by norm_num : (4:ℝ)^4 < (7:ℝ)^3)
  rw [Real.log_pow,Real.log_pow] at he
  norm_num at he
  have h : Real.log 4 / Real.log 7 < 3/4 :=
    (div_lt_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith only [he])
  linarith only [h]

#print axioms XuGap.SelectedSector.stripArgument
#print axioms XuGap.SelectedSector.strip_interior
#print axioms XuGap.SelectedSector.strip_left
#print axioms XuGap.SelectedSector.strip_right
#print axioms XuGap.SelectedSector.strip_fraction
end XuGap.SelectedSector
