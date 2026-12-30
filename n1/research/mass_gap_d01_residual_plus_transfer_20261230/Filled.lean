import MassLift.Delete
import MassLift.Bulk

/-! A scalar with a volume bound preserves the exact filled-torus leaf. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

theorem count_volume (L d a K : ℝ) (H : ℕ) (hd : d = 2 * H * a) :
    K ^ (2 * H) ^ 4 * Real.exp (L * d ^ 4) =
      (K * Real.exp (L * a ^ 4)) ^ (2 * H) ^ 4 := by
  rw [mul_pow K, ← Real.exp_nat_mul]
  congr 2
  rw [hd]
  push_cast
  ring

theorem change_filled {z : Scalar} (g : Grid D) (h : FilledCells D)
    (hc : VolumeChange D z) : FilledCells (reset D z) := by
  intro A k m δ hA hm hδ
  obtain ⟨K,r,hK,b⟩ := h A k m δ hA hm hδ
  obtain ⟨L,t,hL,hv⟩ := hc A hA
  let a := 2 * (m : ℝ) * D.a₀
  have ha : 0 ≤ a := mul_nonneg (by positivity) g.pos.le
  let R := (A.card : ℝ) * L
  have hr : 0 ≤ R := by unfold R; positivity
  refine ⟨K * Real.exp (R * a ^ 4), max r t,
    one_le_mul_of_one_le_of_one_le hK (Real.one_le_exp (by positivity)),?_⟩
  filter_upwards [b,hv] with i hi vi H e
  filter_upwards [hi H e, vi δ hδ] with N hw hn
  obtain ⟨E,hz,he⟩ := hn
  intro w hf
  change Filled A k (max r t) δ a δ (grid H) w at hf
  have hu := fewer_derivatives hf (le_max_right r t)
  have hl : ∀ p ∈ w, p.1 ∈ A := fun p hp => by
    obtain ⟨_,_,h,_⟩ := hu.mem hp
    exact h
  have hv : ∀ s, s.Sublist w → ‖wordVal D.R D.z i N s‖ ≤
      K ^ (2 * H) ^ 4 * (s.map fun _ => (1 : ℝ)).prod := by
    intro s hs
    simpa using hw s (filled_sub (fewer_derivatives hf (le_max_left r t)) hs)
  have b0 : 0 ≤ K := zero_le_one.trans hK
  have bb := volume_word hz he hl (BoundsSplit.inside ha e (Finset.Subset.refl _) hf) hδ
    (Filled.sep ha hδ hf) Prod.snd (fun _ _ => Set.Subset.refl _)
    (fun _ hp => filled_unit hu hp) (fun _ => 1) (by simp) (by simp) (by positivity) hv
  rw [← mul_assoc (A.card : ℝ) L, count_volume R _ a _ H e] at bb
  simpa [reset,a] using bb

#print axioms MassLift.count_volume
#print axioms MassLift.change_filled

end MassLift
end
