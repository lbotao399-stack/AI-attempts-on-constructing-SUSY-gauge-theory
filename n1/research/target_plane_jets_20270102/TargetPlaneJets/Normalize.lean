import TargetPlaneJets.Factor
import TargetGradedClusters.Relative

/-! Compact parameter control for all the translates of a single chart. Every coordinate derivative costs one power of one plus the relative radius. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open TargetGradedClusters
variable {d r : ℕ}
variable (χ : Test d) (hc : HasCompactSupport ⇑χ)
  {b : Fin r → Chart d → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
open Step16Joint
variable {a : Chart d} {δ : ℝ}
abbrev Trans (r : ℕ) := Fin r → ℤ

def vector (z : Trans r) : Chart r := fun i => z i

def lengthScale (z : Trans r) := (radius z:ℝ)+1

theorem length_ge (z : Trans r) : 1 ≤ lengthScale z := by unfold lengthScale; simp

theorem params_small (z : Trans r) {R : ℝ} {p : Chart r} (hp : ‖p‖ ≤ R) :
    params (vector z) (lengthScale z) p ∈ Metric.closedBall (0 : Parameters r) (max 1 R) := by
  have h : 0 < lengthScale z := zero_lt_one.trans_le (length_ge z)
  rw [Metric.mem_closedBall,dist_zero_right,params,Prod.norm_def,Prod.norm_def]
  refine max_le ((le_trans ?_ (le_max_left _ _))) (max_le ?_ (hp.trans (le_max_right _ _)))
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have q : (z i).natAbs ≤ radius z := Finset.le_sup
      (f := fun j => (z j).natAbs) (Finset.mem_univ i)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]
    simp only [vector,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact (Nat.cast_le.mpr q).trans (le_add_of_nonneg_right zero_le_one)
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)]
  exact (inv_le_one_of_one_le₀ (length_ge z)).trans (le_max_left _ _)

theorem compact_price (l : List (Fin r)) (R : ℝ) (m : ℕ) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ (z : Trans r) (p : Chart r), ‖p‖ ≤ R →
       Size m (core χ hc hb l (params (vector z) (lengthScale z) p)) Y := by
  obtain ⟨Y,h,q⟩ := uniform_size (isCompact_closedBall 0 (max 1 R)) (core_cont χ hc hb l) m
  exact ⟨Y,h,fun z p u => q _ (params_small z u)⟩

end
end TargetPlaneJets

#print axioms TargetPlaneJets.Trans
#print axioms TargetPlaneJets.vector
#print axioms TargetPlaneJets.lengthScale
#print axioms TargetPlaneJets.length_ge
#print axioms TargetPlaneJets.params_small
#print axioms TargetPlaneJets.compact_price
