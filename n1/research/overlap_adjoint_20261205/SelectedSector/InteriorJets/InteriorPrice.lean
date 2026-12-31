import InteriorJets.ExitPrice
import InteriorJets.Product

/-! Derivatives of one interior product cost the sum of its constituent rates, retaining each repeated position. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (x : E)
    {n : ℕ} (f : Fin n → E → ℝ) (A : Fin n → ℝ)
    (df : ∀ i, ContDiff ℝ K (f i))
    (bd : ∀ i k, k ≤ K → ‖iteratedFDeriv ℝ k (f i) x‖ ≤ A i ^ k)

include df bd in
theorem product_rate (k : ℕ) (hk : k ≤ K) :
    ‖iteratedFDeriv ℝ k (fun z => ∏ i, f i z) x‖ ≤ (∑ i, A i)^k := by
  have h := products x (fun i (_ : Unit) => f i) A (fun i _ => df i)
    (fun i m hm => by simpa using bd i m hm) k hk
  simpa using h

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.product_rate
