import TargetLocalNoise.Scale

/-! For one active test the only necessary radial information is the segment in the old field. No common path in the support of the density is used. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
open TargetLocalWard
theorem radial_descent {G : E → Y} {p : E} (hu : ‖p‖ ≤ 1)
    (hd : ∀ z ∈ segment ℝ 0 p, ContDiffAt ℝ 6 G z) {k : ℕ} (hk : k < 6)
    {q b : ℝ} (hq : ‖iteratedFDeriv ℝ k G 0‖ ≤ q)
    (hb : ∀ z ∈ segment ℝ 0 p, ‖iteratedFDeriv ℝ (k+1) G z‖ ≤ b)
    (z : E) (hz : z ∈ segment ℝ 0 p) :
    ‖iteratedFDeriv ℝ k G z‖ ≤ b+q := by
  have cv : Convex ℝ (segment ℝ 0 p) := convex_segment (0:E) p
  have hn := (norm_nonneg _).trans (hb z hz)
  have hc : segment ℝ (0:E) p ⊆ Metric.closedBall (0:E) 1 :=
    (convex_closedBall _ _).segment_subset (Metric.mem_closedBall_self (by norm_num))
      (mem_closedBall_zero_iff.mpr hu)
  have he := cv.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hd x hx).differentiableAt_iteratedFDeriv
      (m:=k) (by exact_mod_cast hk))
    (fun x hx => by rw [norm_fderiv_iteratedFDeriv]; exact hb x hx)
    (left_mem_segment _ _ _) hz
  rw [sub_zero] at he
  exact (norm_le_norm_sub_add _ (iteratedFDeriv ℝ k G 0)).trans
    (add_le_add (he.trans (mul_le_of_le_one_right hn (mem_closedBall_zero_iff.mp (hc hz)))) hq)

theorem on_segment {F : X → Y} {p : E} {M t q : ℝ} {R : E →L[ℝ] X}
    (hu : ‖p‖ ≤ 1) (ht : ‖R‖ ≤ t)
    (hf : ∀ x ∈ segment ℝ 0 (R p), Outer F x M)
    (h0 : F 0 = 0) (h1 : fderiv ℝ F 0 = 0)
    (h2 : ‖iteratedFDeriv ℝ 2 (F ∘ R) 0‖ ≤ q)
    {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (F ∘ R) p‖ ≤ M * t^3 + q := by
  have img (x : E) (hx : x ∈ segment ℝ 0 p) : Outer F (R x) M := by
    apply hf
    rcases hx with ⟨a,b,ha,hb,he,rfl⟩
    exact ⟨a,b,ha,hb,he,by simp⟩
  have hd (x : E) (hx : x ∈ segment ℝ 0 p) : ContDiffAt ℝ 6 (F ∘ R) x :=
    (img x hx).1.comp x R.contDiff.contDiffAt
  have h3 (x : E) (hx : x ∈ segment ℝ 0 p) :
      ‖iteratedFDeriv ℝ 3 (F ∘ R) x‖ ≤ M*t^3 :=
    (norm_linear_jet R (img x hx).1 (by decide : 3 ≤ 6)).trans
      (mul_le_mul ((img x hx).2 _ (by decide)) (pow_le_pow_left₀ (norm_nonneg _) ht _)
        (by positivity) ((norm_nonneg _).trans ((img x hx).2 3 (by decide))))
  have e2 := radial_descent hu hd (by decide : 2 < 6) h2 h3
  have e1 : ‖iteratedFDeriv ℝ 1 (F ∘ R) 0‖ ≤ 0 := by
    rw [norm_iteratedFDeriv_one,fderiv_comp _
      ((img 0 (left_mem_segment _ _ _)).1.differentiableAt (by norm_num)) R.differentiableAt]
    simp [h1]
  have b1 := radial_descent hu hd (by decide : 1 < 6) e1 e2
  have e0 : ‖iteratedFDeriv ℝ 0 (F ∘ R) 0‖ ≤ 0 := by simp [h0]
  have b0 := radial_descent hu hd (by decide : 0 < 6) e0 b1
  have hp := right_mem_segment ℝ (0:E) p
  interval_cases k
  · simpa only [add_zero] using b0 p hp
  · simpa only [add_zero] using b1 p hp
  · exact e2 p hp

end
end TargetLocalNoise

#print axioms TargetLocalNoise.radial_descent
#print axioms TargetLocalNoise.on_segment
