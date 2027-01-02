import InteriorJets.Complement

/-! A single stop term and a continuation through a smooth multiplier. The bound is linear in the rates before taking a positive derivative power. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (x : E)
    {A : ℝ} (f : E → ℝ) (df : ContDiff ℝ K f) (pos : 0 ≤ f x)
    (bd : ∀ k ≤ K, ‖iteratedFDeriv ℝ k f x‖ ≤ A^k)

variable {I : Type} [Fintype I] {B : ℝ} (g : I → E → ℝ) (dg : ∀ i, ContDiff ℝ K (g i))
    (be : ∀ k ≤ K, ∑ i, ‖iteratedFDeriv ℝ k (g i) x‖ ≤ B^k)

include df bd dg be in
theorem continued (k : ℕ) (hk : k ≤ K) :
    (∑ i, ‖iteratedFDeriv ℝ k (fun z => f z * g i z) x‖) ≤ (A+B)^k := by
  have h := combine x (fun _ : Unit => f) g (A := A) (B := B) (P := 1)
    (fun _ => df) dg (fun i hi => by simpa using bd i hi)
    (fun i hi => by simpa using be i hi) k hk
  simpa using h

include df bd dg be in
theorem stop_bound (stop : E → ℝ) (n : ℕ) (hn : n ≤ K) (nz : n ≠ 0)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (cost : ‖iteratedFDeriv ℝ n stop x‖ ≤ A^n) :
    ‖iteratedFDeriv ℝ n stop x‖ +
      (∑ i, ‖iteratedFDeriv ℝ n (fun z => f z * g i z) x‖) ≤ (2*A+B)^n := by
  rw [two_mul,add_assoc]
  exact (add_le_add cost (continued x f df bd g dg be n hn)).trans
    (positive_orders ha (add_nonneg ha hb) n nz)

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.continued
#print axioms XuGap.InteriorJets.stop_bound
