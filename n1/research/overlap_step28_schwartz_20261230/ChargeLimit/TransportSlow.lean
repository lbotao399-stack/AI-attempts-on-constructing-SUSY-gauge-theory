import ChargeLimit.TransportCorrection

/-! Transfer the scalar approximation from the bare image to the recursively corrected image. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {E : ℕ → Type} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℂ (E s)]
variable {s i n N : ℕ}
variable {T : Tower E} {p : Prices}
variable {D : Read →ₗ[ℂ] E (s+1)}

lemma Step.change (h : Step T p s) (f : Frame T p s) (g : Frame T p (s+1))
    (hd : Section T p (s+1) D) (x : Read) :
    ‖(Real.sqrt (p.L s):ℂ) • T.matrix s D x -
      (Real.sqrt (p.L s):ℂ) • T.matrix s (T.raw (s+1)) x‖ ≤
      p.A s * (p.B s / p.L s * (9 * p.A (s+1))) * ‖x‖ := by
  rw [← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  simp only [Tower.matrix,LinearMap.comp_apply,← map_sub]
  apply (mul_le_mul_of_nonneg_left (f.read _) (Real.sqrt_nonneg _)).trans
  rw [mul_left_comm,mul_assoc _ _ ‖x‖]
  exact mul_le_mul_of_nonneg_left (by simpa only [map_sub] using h.correct f g hd x) f.pos.le

theorem Step.near (h : Step T p s) (f : Frame T p s) (g : Frame T p (s+1))
    (hd : Section T p (s+1) D) :
    Near (p.cost s) (p.L s) (p.H s) (T.matrix s D) := by
  refine ⟨h.raw.low,h.raw.high,fun x => ?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _
    ((Real.sqrt (p.L s):ℂ) • T.matrix s (T.raw (s+1)) x) _).trans
  apply (add_le_add (h.change f g hd x) (h.raw.close x)).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
  rw [div_mul_eq_mul_div,← mul_div_assoc,← add_div,add_comm]
  exact div_le_div_of_nonneg_right
    (cost_change (h.one f) h.parent g.pos.le h.child) h.ratio.lpos.le

end ChargeLimit.Transport
