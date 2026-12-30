import SelectedSector.StripBound

/-! Division periods (3). The negative real half uses the same
holomorphic function composed with the reflection through zero. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open Metric Complex.HadamardThreeLines

theorem strip_return (f : ℂ → ℂ) {A M V R : ℝ} (hr : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hm : ∀ z ∈ ball (0:ℂ) R, ‖f z‖ ≤ Real.exp (M * V))
    (ha : ∀ y ∈ Icc (-(1/8):ℝ) (1/8), ‖f ↑(R*y)‖ < Real.exp (-A * V))
    (hp : 0 ≤ V) (hs : 0 ≤ M+A) (t : ℝ) (ht : t ∈ Icc (-(1/4):ℝ) (1/4)) :
    ‖f ↑(R*t)‖ ≤ Real.exp ((M-(1-Real.log 4/Real.log 7)*(M+A))*V) := by
  have hw : Real.exp (-A * V) ≤ Real.exp ((M-(1-Real.log 4/Real.log 7)*(M+A))*V) := by
    rw [Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_right _ hp
    linarith only [mul_nonneg (div_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 7))) hs]
  by_cases h : |t| ≤ 1/8
  · exact (ha t (abs_le.mp h)).le.trans hw
  obtain ⟨v,hv,e⟩ := strip_right (not_le.mp h).le (abs_le.mpr ht)
  have aux (s : ℝ) (hn : |s| = 1) (he : s * |t| = t) :
      ‖f ↑(R*t)‖ ≤ Real.exp ((M-(1-Real.log 4/Real.log 7)*(M+A))*V) := by
    let g (z : ℂ) := (R:ℂ) * (s*z)
    have maps : MapsTo g (ball 0 1) (ball 0 R) := by
      intro z hz
      unfold g
      rw [mem_ball_zero_iff,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,hn,one_mul]
      exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hz)
    have hh := strip_bound (f ∘ g) (hf.comp (by unfold g; fun_prop) maps)
      (fun z hz => hm _ (maps hz)) (A := A) (by
        intro y hy
        have hy' : |s*y| ≤ 1/8 := by rw [abs_mul,hn,one_mul]; exact abs_le.mpr hy
        simpa only [Function.comp_apply,g,Complex.ofReal_mul] using
          (ha (s*y) (abs_le.mp hy')).le) hv hp hs
    simpa only [Function.comp_apply,g,e,← Complex.ofReal_mul,he] using hh
  rcases le_total 0 t with ht'|ht'
  · exact aux 1 (by simp) (by rw [one_mul,abs_of_nonneg ht'])
  · exact aux (-1) (by simp) (by rw [neg_one_mul,abs_of_nonpos ht',neg_neg])

#print axioms XuGap.SelectedSector.strip_return
end XuGap.SelectedSector
