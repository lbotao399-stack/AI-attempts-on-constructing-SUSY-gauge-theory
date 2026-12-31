import ChargeLimit.TransportSlow

/-! The corrected section has price at most eight times the local stencil price. -/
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

lemma Step.image_corrected (h : Step T p s) (f : Frame T p s) (g : Frame T p (s+1))
    (hd : Section T p (s+1) D) (x : Read) :
    Real.sqrt (p.L s) * ‖T.step s (D x)‖ ≤ 2*p.A s * ‖x‖ := by
  have he := h.correct f g hd x
  have ht := cost_lift (h.one f) g.pos.le h.child h.ratio
  have hh := he.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  apply (mul_le_mul_of_nonneg_left
    (norm_le_norm_sub_add (T.step s (D x)) (T.step s (T.raw (s+1) x)))
    (Real.sqrt_nonneg _)).trans
  rw [mul_add]
  exact (add_le_add hh (h.image x)).trans
    (by nlinarith [mul_le_mul_of_nonneg_right f.one (norm_nonneg x)])

theorem Step.section (h : Step T p s) (f : Frame T p s) (g : Frame T p (s+1))
    (hd : Section T p (s+1) D) : Section T p s (T.lower s D) := by
  have hh := h.near f g hd
  refine ⟨hh.redo h.ratio,fun x => ?_⟩
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr h.ratio.lpos)
  apply (h.image_corrected f g hd (back (T.matrix s D) x)).trans
  apply (mul_le_mul_of_nonneg_left (hh.inverse h.ratio x)
    (mul_nonneg (by norm_num) f.pos.le)).trans
  exact le_of_eq (by ring)

theorem Step.intertwine (h : Step T p s) (f : Frame T p s) (g : Frame T p (s+1))
    (hd : Section T p (s+1) D) (x : Read) :
    T.step s (D x) = T.lower s D (T.matrix s D x) := by
  simp only [Tower.lower,LinearMap.comp_apply,(h.near f g hd).undo h.ratio]

end ChargeLimit.Transport
