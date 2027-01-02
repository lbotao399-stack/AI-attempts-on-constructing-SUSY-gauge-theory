import TargetLocalNoise.Slope

/-! All orders on the closed test ball, before insertion of the density. The single segment from the identity to the random origin suffices. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
open TargetLocalWard

def budget (M r s d : ℝ) := 720 * M * r^3 + 2 * M * s^2 + 4326 * M * loss d

structure Sample (F : X → Y) (A : E → X) (M r d : ℝ) : Prop where
  start : ‖A 0‖ ≤ d
  radial : ∀ x ∈ segment ℝ 0 (A 0), Outer F x M
  inner : ∀ z, ‖z‖ ≤ 1 → Inner A z r d
  outer : ∀ z, ‖z‖ ≤ 1 → Outer F (A z) M

theorem Sample.smooth {F : X → Y} {A : E → X} {M r d : ℝ}
    (h : Sample F A M r d) (z : E) (hz : ‖z‖ ≤ 1) : ContDiffAt ℝ 6 (F ∘ A) z :=
  (h.outer z hz).1.comp z (h.inner z hz).1

theorem sample_bound {F : X → Y} {A : E → X} {M r d s : ℝ}
    (h : Sample F A M r d) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h0 : F 0 = 0) (h1 : fderiv ℝ F 0 = 0)
    (h2 : ‖iteratedFDeriv ℝ 2 (F ∘ fderiv ℝ A 0) 0‖ ≤ M * (s+d)^2)
    {k : ℕ} (hk : k ≤ 6) (z : E) (hz : ‖z‖ ≤ 1) :
    ‖iteratedFDeriv ℝ k (F ∘ A) z‖ ≤ budget M r s d := by
  have d0 := (norm_nonneg _).trans h.start
  have m := (norm_nonneg _).trans ((h.outer z hz).2 0 (by decide))
  have hL := mul_nonneg m (loss_pos d0)
  have highJet (i : ℕ) (h3 : 3 ≤ i) (hi : i ≤ 6) (x : E) (hx : ‖x‖ ≤ 1) :=
    high (h.outer x hx) (h.inner x hx) d0 hr hr' h3 hi
  unfold budget
  rcases le_or_gt 3 k with hi|hi
  · exact (highJet k hi hk z hz).trans (by linarith [mul_nonneg m (sq_nonneg s)])
  obtain ⟨e0,e1,e2⟩ := origin h.radial (h.inner 0 (by simp)) h.start hr' h0 h1 h2
  have a2 := descend h.smooth (by decide : 2 < 6) e2 (highJet 3 le_rfl (by decide))
  have a1 := descend h.smooth (by decide : 1 < 6) e1 a2
  have a0 := descend h.smooth (by decide : 0 < 6) e0 a1
  interval_cases k
  · exact (a0 z hz).trans (by linarith)
  · exact (a1 z hz).trans (by linarith)
  · exact (a2 z hz).trans (by linarith)

end
end TargetLocalNoise

#print axioms TargetLocalNoise.budget
#print axioms TargetLocalNoise.Sample
#print axioms TargetLocalNoise.Sample.smooth
#print axioms TargetLocalNoise.sample_bound
