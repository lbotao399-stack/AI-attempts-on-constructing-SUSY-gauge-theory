import TargetLocalWard.Orders

/-! Control lower derivatives on the closed unit ball from their values at the origin and the next derivative. No information outside that ball is used. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem norm_increment {G : E → Y} {k : ℕ}
    (hd : ∀ z, ‖z‖ ≤ 1 → DifferentiableAt ℝ (iteratedFDeriv ℝ k G) z)
    {r : ℝ} (hr : ∀ z, ‖z‖ ≤ 1 → ‖iteratedFDeriv ℝ (k+1) G z‖ ≤ r)
    {z : E} (hz : ‖z‖ ≤ 1) :
    ‖iteratedFDeriv ℝ k G z - iteratedFDeriv ℝ k G 0‖ ≤ r * ‖z‖ := by
  have hs : Convex ℝ (Metric.closedBall (0:E) 1) := convex_closedBall _ _
  have mem {x : E} : x ∈ Metric.closedBall (0:E) 1 ↔ ‖x‖ ≤ 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
  simpa only [sub_zero] using hs.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => hd x (mem.mp hx))
    (fun x hx => by rw [norm_fderiv_iteratedFDeriv]; exact hr x (mem.mp hx))
    (mem.mpr (by simp : ‖(0 : E)‖ ≤ 1)) (mem.mpr hz)

theorem descend {G : E → Y} {k : ℕ}
    (hd : ∀ z, ‖z‖ ≤ 1 → ContDiffAt ℝ 6 G z) (hk : k < 6)
    {p r : ℝ} (hp : ‖iteratedFDeriv ℝ k G 0‖ ≤ p)
    (hr : ∀ z, ‖z‖ ≤ 1 → ‖iteratedFDeriv ℝ (k+1) G z‖ ≤ r)
    (z : E) (hz : ‖z‖ ≤ 1) :
    ‖iteratedFDeriv ℝ k G z‖ ≤ r + p := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr z hz)
  have e := norm_increment (fun x hx => (hd x hx).differentiableAt_iteratedFDeriv
    (m:=k) (by exact_mod_cast hk)) hr hz
  exact (norm_le_norm_sub_add _ (iteratedFDeriv ℝ k G 0)).trans
    (add_le_add (e.trans (mul_le_of_le_one_right hr0 hz)) hp)

theorem down_to_zero {G : E → Y} (hd : ∀ z, ‖z‖ ≤ 1 → ContDiffAt ℝ 6 G z)
    (h0 : G 0 = 0) (h1 : ‖iteratedFDeriv ℝ 1 G 0‖ = 0)
    {p r : ℝ} (hp : ‖iteratedFDeriv ℝ 2 G 0‖ ≤ p)
    (hr : ∀ z, ‖z‖ ≤ 1 → ‖iteratedFDeriv ℝ 3 G z‖ ≤ r)
    {k : ℕ} (hk : k ≤ 2) (z : E) (hz : ‖z‖ ≤ 1) :
    ‖iteratedFDeriv ℝ k G z‖ ≤ r + p := by
  have b2 := descend hd (by decide : 2 < 6) hp hr
  have b1 : ∀ x, ‖x‖ ≤ 1 → ‖iteratedFDeriv ℝ 1 G x‖ ≤ r + p := by
    simpa only [add_zero] using descend hd (by decide : 1 < 6) h1.le b2
  have b0 : ‖iteratedFDeriv ℝ 0 G 0‖ ≤ 0 := by simp [h0]
  interval_cases k
  · simpa only [add_zero] using descend hd (by decide : 0 < 6) b0 b1 z hz
  · exact b1 z hz
  · exact b2 z hz

end
end TargetLocalWard

#print axioms TargetLocalWard.norm_increment
#print axioms TargetLocalWard.descend
#print axioms TargetLocalWard.down_to_zero
