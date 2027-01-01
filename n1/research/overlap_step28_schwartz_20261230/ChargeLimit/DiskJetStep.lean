import ChargeLimit.DiskJetRegion

/-! Each divided difference costs two inverse radii by Schwarz's lemma. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.DiskJet

variable {f : ℂ → ℂ} {L r M a b : ℝ} {z : ℂ}

lemma Region.step_diff (h : Region f L r M) (hz : L * ‖z‖ < r) :
    DifferentiableAt ℂ (step f) z := by
  let S := {z : ℂ | L * ‖z‖ < r}
  have hd : DifferentiableOn ℂ f S := fun w hw => (h.atPoint w hw).1.differentiableWithinAt
  have ht := (Complex.differentiableOn_dslope
    (h.interior.1.mem_nhds h.interior.2)).mpr hd
  exact ht.differentiableAt (h.interior.1.mem_nhds hz)

theorem Region.slope (h : Region f L r M) : Region (step f) L r (2 * M * L / r) := by
  refine ⟨h.length,h.radius,fun z hz => ⟨h.step_diff hz,?_⟩⟩
  rcases h.length.eq_or_lt with he|hl
  · subst L
    rw [h.flat]
    simp
  have hh : ∀ w ∈ ball (0:ℂ) (r/L), L*‖w‖ < r :=
    fun w hw => (lt_div_iff₀' hl).mp (by simpa using hw)
  have hd : DifferentiableOn ℂ f (ball 0 (r/L)) :=
    fun w hw => (h.atPoint w (hh w hw)).1.differentiableWithinAt
  have hm : MapsTo f (ball 0 (r/L)) (closedBall (f 0) (2*M)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.atPoint _ (hh w hw)).2 h.center.2)
  have hb := Complex.norm_dslope_le_div_of_mapsTo_ball hd hm
    (show z ∈ ball 0 (r/L) by simpa using (lt_div_iff₀' hl).mpr hz)
  exact hb.trans_eq (by rw [div_div_eq_mul_div])

lemma Region.change (h : Region f L r M) (hz : L * ‖z‖ < r) :
    ‖f z - f 0‖ ≤ (2*M/r)*(L*‖z‖) := by
  rw [← equation,norm_mul]
  refine (mul_le_mul_of_nonneg_left (h.slope.atPoint _ hz).2 (norm_nonneg z)).trans_eq ?_
  ring

end ChargeLimit.DiskJet
