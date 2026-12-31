import ChargeLimit.TransportLeak

/-! The array and leakage can be charged together, including the norm of the reprojection. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {E : ℕ → Type} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℂ (E s)]
variable {s i n N : ℕ}
variable {T : Tower E} {p : Prices}

lemma local_sum {A X Y Z V : ℝ} (ha : 0 ≤ A) (hz : Z ≤ A * V)
    (hx : X ≤ V + Y) (hy : Y ≤ 8*A*Z) :
    X + Z ≤ (1 + A + 8*A*A) * V := by
  have hu := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 8*A)
  linarith

lemma Step.local_estimate (h : Step T p s) (f : Frame T p s)
    {D : Read →ₗ[ℂ] E s} (hd : Section T p s D) {v : E (s+1)}
    (hv : T.read (s+1) v = 0) :
    ‖T.step s v - D (T.read s (T.step s v))‖ + ‖T.read s (T.step s v)‖ ≤
      decay (p.cost s) (p.L s) * ‖v‖ := by
  have hp := f.pos
  have hl := h.ratio.lpos
  apply (local_sum hp.le (f.read _) (norm_sub_le _ _) (hd.bound _)).trans
  apply (mul_le_mul_of_nonneg_left ((decay_scaled hl).mp (h.zero _ hv))
    (by positivity)).trans
  rw [← mul_assoc,decay,decay,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (cost_proj (h.one f) hp.le h.parent) (by positivity))
    (norm_nonneg _)

theorem Estimates.step_bound (e : Estimates T p N) (hs : s < N) (x : E N) :
    ‖T.Q N s x‖ + ‖T.z N s x‖ ≤
      decay (p.cost s) (p.L s) * ‖T.Q N (s+1) x‖ := by
  rw [e.remainder hs]
  exact (e.step s hs).local_estimate (e.frame s hs.le) (e.sections hs.le)
    (e.kernel (s:=s+1) hs x)

end ChargeLimit.Transport
