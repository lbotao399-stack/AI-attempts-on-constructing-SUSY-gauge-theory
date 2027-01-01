import SparseRunning.Invariant
import SparseRunning.Reduce

/-! For a generator acting on each slot by the same matrix, a triangular block replaces the square block. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

theorem by_two {n : ℕ} (m : Fin n → Fin n → ℂ)
    (M : (Table n) →L[ℂ] (Table n)) (eq : M = -(left m + right m)) (ℓ : (Table n) →L[ℂ] ℂ) {F E : ℝ → (Table n)}
    {h γ C : ℝ} (p : 0 < h) (g : 0 < γ)
    (hE : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖E r‖ ≤ C * r ^ γ)
    (hF : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt F ((r⁻¹ : ℝ) • (M (F r) + E r)) r)
    (test : TraceTest (triangle n) (fun m => ℓ (F (radius h m)))) : False := by
  subst M
  exact by_span (space m) (unit_in m) _ (invariant m) ℓ p g hE hF (rank_space m) test

end SparseRunning

#print axioms SparseRunning.by_two
