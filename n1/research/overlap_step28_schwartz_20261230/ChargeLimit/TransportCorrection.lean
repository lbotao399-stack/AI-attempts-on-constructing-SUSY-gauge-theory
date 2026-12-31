import ChargeLimit.TransportTower

/-! A bounded section differs from the raw stencils by an array in the kernel. Transport of the difference costs an extra full scale. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {E : ℕ → Type} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℂ (E s)]
variable {s i n N : ℕ}
variable {T : Tower E} {p : Prices}

lemma Frame.pos (h : Frame T p s) : 0 < p.A s := zero_lt_one.trans_le h.one
lemma Step.one (h : Step T p s) (f : Frame T p s) : 1 ≤ p.B s := f.one.trans h.parent

structure Section (T : Tower E) (p : Prices) (s : ℕ) (D : Read →ₗ[ℂ] E s) : Prop where
  right : ∀ x, T.read s (D x) = x
  bound : ∀ x, ‖D x‖ ≤ 8*p.A s * ‖x‖

lemma Frame.section (f : Frame T p s) : Section T p s (T.raw s) := by
  refine ⟨f.right,fun x => (f.raw x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith [f.one]) (norm_nonneg _)

lemma Section.gap {D : Read →ₗ[ℂ] E s} (h : Section T p s D)
    (f : Frame T p s) (x : Read) : ‖D x - T.raw s x‖ ≤ 9*p.A s * ‖x‖ := by
  exact (norm_sub_le _ _).trans ((add_le_add (h.bound x) (f.raw x)).trans
    (le_of_eq (by ring)))

variable {D : Read →ₗ[ℂ] E (s+1)}

lemma Step.correct (h : Step T p s) (f : Frame T p s) (g : Frame T p (s+1))
    (hd : Section T p (s+1) D) (x : Read) :
    Real.sqrt (p.L s) * ‖T.step s (D x) - T.step s (T.raw (s+1) x)‖ ≤
      (p.B s / p.L s * (9 * p.A (s+1))) * ‖x‖ := by
  have hb : 0 < p.B s := f.pos.trans_le h.parent
  have hl := h.ratio.lpos
  rw [← map_sub,mul_assoc (p.B s / p.L s)]
  apply (h.zero _ (by rw [map_sub,hd.right,g.right,sub_self])).trans
  exact mul_le_mul_of_nonneg_left (hd.gap g x) (by positivity)

end ChargeLimit.Transport
