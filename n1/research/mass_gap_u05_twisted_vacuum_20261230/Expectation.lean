import TwistedVacuum.Eliminate

/-! Pass from every finite sample to the product probability law. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {K : X → X → ℝ} {n : ℕ}


theorem residual_nonneg (hs : ∀ x y, K x y = K y x)
    (hd : Integrable (fun x => K x x) μ) (hr : ∀ x, Integrable (K x) μ)
    (hm : Integrable (row μ K) μ)
    (h : ∀ (r : ℕ) (v : Fin r → X), Positive (fun i j => K (v i) (v j)))
    (m : ℕ) (x : Fin n → X) : 0 ≤ residual μ K m x := by
  induction m generalizing n with
  | zero => exact residual_zero h x
  | succ m ih =>
    rw [← eliminate hs hd hr hm m x]
    exact integral_nonneg fun y => ih (Fin.cons y x)

theorem diagonal_eliminated {D M : ℝ}
    (h : ∀ m : ℕ, 0 ≤ (m : ℝ) * D + (m : ℝ) * (m - 1 : ℝ) * M) : 0 ≤ M := by
  by_contra! hM
  obtain ⟨k,hk⟩ := exists_nat_gt (D / (-M))
  have hk' := (div_lt_iff₀ (by linarith : 0 < -M)).mp hk
  have hn : D + k * M < 0 := by linarith
  have hn' := mul_neg_of_pos_of_neg (show 0 < (k : ℝ) + 1 by positivity) hn
  have h' := h (k+1)
  push_cast at h'
  linarith

theorem total_nonneg (hs : ∀ x y, K x y = K y x)
    (hd : Integrable (fun x => K x x) μ) (hr : ∀ x, Integrable (K x) μ)
    (hm : Integrable (row μ K) μ)
    (h : ∀ (r : ℕ) (v : Fin r → X), Positive (fun i j => K (v i) (v j))) :
    0 ≤ total μ K := by
  apply diagonal_eliminated (D := diag μ K)
  intro m
  simpa [residual,energy] using residual_nonneg hs hd hr hm h m (Fin.elim0 : Fin 0 → X)

#print axioms TwistedVacuum.residual_nonneg
#print axioms TwistedVacuum.diagonal_eliminated
#print axioms TwistedVacuum.total_nonneg

end TwistedVacuum
end
