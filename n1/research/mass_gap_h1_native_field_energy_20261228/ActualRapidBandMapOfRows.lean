import XuGap.ActualRapidBandMap
noncomputable section
open Filter Topology
open scoped InnerProductSpace BigOperators
namespace XuGap
section FromRows
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (R : UnitResolution H) (A : ℕ → H →L[ℂ] H)
def actualRapidBandMapOfRows
    (h : ∀ p : ℕ, ∃ C : ℝ, ∃ m : ℕ, 0 ≤ C ∧ ∀ (j k : ℕ) (v : H),
      (1+(j:ℝ))^p*‖R.band j (A k v)‖ ≤ C*(1+(k:ℝ))^m*‖v‖) :
    ActualRapidBandMap R where
  column := A
  rapid := h
  size := by
    obtain ⟨C,m,hC,hrow⟩ := h 2
    refine ⟨2*C,m,by positivity,fun k => ?_⟩
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hlim := (R.exhaustive (A k v)).norm
    apply le_of_tendsto hlim
    exact Eventually.of_forall fun n => by
      refine (norm_sum_le _ _).trans ?_
      have hsum (j : ℕ) : ‖R.band j (A k v)‖ ≤
          (C*(1+(k:ℝ))^m*‖v‖)*(1/(1+(j:ℝ))^2) := by
        have hj := hrow j k v
        rw [mul_one_div]
        exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using hj)
      calc
        _ ≤ ∑ j ∈ Finset.range n,(C*(1+(k:ℝ))^m*‖v‖)*(1/(1+(j:ℝ))^2) :=
          Finset.sum_le_sum fun j _ => hsum j
        _ ≤ 2*(C*(1+(k:ℝ))^m*‖v‖) := band_series (by positivity) n
        _ = _ := by ring

#print axioms XuGap.actualRapidBandMapOfRows
end FromRows
end XuGap
