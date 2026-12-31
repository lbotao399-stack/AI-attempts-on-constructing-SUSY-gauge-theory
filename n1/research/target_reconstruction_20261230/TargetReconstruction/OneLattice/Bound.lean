import TargetReconstruction.OneLattice.Nodes
import D4Bridge.TestComplete

namespace TargetReconstruction.OneLattice
open Filter Paper SchwartzKernel
open scoped Topology Uniformity
noncomputable section

variable {k : ℕ}

/-- Expand each slot as a difference to move a uniform bound to the origin. -/
private theorem boundAtZero (L : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ)
    (a : Fin k → Test) (m : ℕ) {ε C : ℝ} (hε : 0 < ε)
    (hb : ∀ h : Fin k → Test, (∀ j, sn m (h j) < ε) → ‖L (a + h)‖ ≤ C)
    (g : Fin k → Test) (hg : ∀ j, sn m (g j) < ε) :
    ‖L g‖ ≤ 2 ^ k * C := by
  have he : L g = ∑ s : Finset (Fin k), L (s.piecewise (a + g) (-a)) := by
    rw [← L.map_add_univ, add_comm a, add_neg_cancel_right]
  rw [he]
  suffices ∀ s : Finset (Fin k), ‖L (s.piecewise (a + g) (-a))‖ ≤ C by
    exact (norm_sum_le_of_le _ (fun i _ => this i)).trans (by simp)
  intro s
  let d (j : Fin k) : ℂ := if j ∈ s then 1 else -1
  have hd (j : Fin k) : ‖d j‖ = 1 := by simp [d, apply_ite norm]
  have heq : s.piecewise (a + g) (-a) = fun j => d j • (a + s.piecewise g 0) j := by
    funext j
    by_cases hj : j ∈ s <;> simp [d, hj]
  rw [heq, L.map_smul_univ, norm_smul, norm_prod]
  simp only [hd, Finset.prod_const_one, one_mul]
  apply hb
  intro j
  by_cases hj : j ∈ s <;> simp [hj, hg j, hε]

/-- Scale each nonzero slot to half the radius. -/
private theorem boundByProduct (L : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ)
    (m : ℕ) {ε C : ℝ} (hε : 0 < ε)
    (hb : ∀ g : Fin k → Test, (∀ j, sn m (g j) < ε) → ‖L g‖ ≤ C)
    (g : Fin k → Test) : ‖L g‖ ≤ C / (ε / 2) ^ k * ∏ j, sn m (g j) := by
  by_cases h : ∃ j, sn m (g j) = 0
  · obtain ⟨j, hj⟩ := h
    have hz : g j = 0 := by
      ext x
      exact norm_le_zero_iff.mp ((norm_le_sn m (g j) x).trans_eq hj)
    rw [L.map_coord_zero j hz, norm_zero, Finset.prod_eq_zero (Finset.mem_univ j) hj, mul_zero]
  push Not at h
  let d (j : Fin k) : ℂ := ↑((ε / 2) / sn m (g j))
  have hd (j : Fin k) : ‖d j‖ = (ε / 2) / sn m (g j) := by
    unfold d
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (half_pos hε).le (sn_nonneg _ _))]
  have hb' := hb (fun j => d j • g j) fun j => by
    rw [map_smul_eq_mul, hd, div_mul_cancel₀ _ (h j)]
    exact half_lt_self hε
  rw [L.map_smul_univ, norm_smul, norm_prod] at hb'
  simp only [hd] at hb'
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb'
  have hp := Finset.prod_pos (s := Finset.univ) fun j _ => lt_of_le_of_ne (sn_nonneg m (g j)) (Ne.symm (h j))
  rw [div_mul_eq_mul_div, div_le_iff₀ hp] at hb'
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact hb'

/-- Pointwise bounded continuous multilinear forms share a product seminorm bound. -/
theorem boundNode : BoundNode := by
  intro k L hcont hpt
  letI := XuGap.NativeSchwartz.test_complete Space
  letI : (𝓤 Test).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let K (c : ℕ) := {g : Fin k → Test | ∀ n, ‖L n g‖ ≤ (c : ℝ)}
  have hc (c : ℕ) : IsClosed (K c) := by
    simp only [K, Set.setOf_forall]
    exact isClosed_iInter fun n => isClosed_le (hcont n).norm continuous_const
  have hcover : ⋃ c, K c = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨C, hC⟩ := hpt g
    exact Set.mem_iUnion.mpr ⟨⌈C⌉₊, fun n => (hC n).trans (Nat.le_ceil C)⟩
  obtain ⟨c, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hc hcover
  rw [mem_interior_iff_mem_nhds, ← map_add_left_nhds_zero, Filter.mem_map, nhds_pi] at ha
  obtain ⟨⟨I, s, ε⟩, ⟨-, hε⟩, hsub⟩ :=
    (schwartz_withSeminorms ℂ Space ℂ).hasBasis_zero_ball.pi_self.mem_iff.mp ha
  obtain ⟨m, hm⟩ := sup_le_sn (V := Space) s
  change 0 < ε at hε
  refine ⟨2 ^ k * c / (ε / 2) ^ k, m, by positivity, fun n => ?_⟩
  apply boundByProduct (L n) m hε
  apply boundAtZero (L n) a m hε
  intro g hg
  exact @hsub g (fun j _ => (Seminorm.mem_ball_zero _).mpr ((hm _).trans_lt (hg j))) n

end
end TargetReconstruction.OneLattice
