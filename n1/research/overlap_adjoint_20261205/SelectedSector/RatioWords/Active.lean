import RatioWords.Signed

/-! Contract the inherited active coordinates, keeping the unrestricted intermediate coordinates and the selected mean. -/
namespace XuGap.RatioWords
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
open Matrix ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open WindowJets (Bounds Geometry decay)
variable {G I Γ : Type} {A E : Matrix G G ℝ} {d : G → G → ℝ}
  {σ P Q e a t L H K : ℝ}
open WindowJets (Control Locality Family cost mass discrepancy)
open ActualSelectedWindowMean851 (actualFullMean)
variable [Fintype G]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : X}
  {N : ℕ} {D ρ μ M B T r S : ℝ} {U : X → Matrix G G ℝ} {j : G → ℝ}
variable [DecidableEq G] {O : NativeWindowRoster G}
  {β : ℂ} {g : ℝ} {loc : I ↪ G}
open ActiveLaw (active fill fill_inside support_sum fill_quadratic exponent)
open WindowLog (mean energy)
variable (A : Matrix G G ℝ) (O : NativeWindowRoster G) (j : G → ℝ) {g : ℝ} (hg : 0 < g)
open scoped Matrix.Norms.Operator
variable (s : Finset G)

def line (s : Finset G) (g : ℝ) (z : s → ℝ) :=
  ∑ i : s, ratioExponent A O j (((g^2)⁻¹ : ℝ) : ℂ) g
    (Function.Embedding.subtype (· ∈ s)) z (.linear i)

def block (s : Finset G) (g : ℝ) (z : s → ℝ) (n : ℕ) :=
  ∑ i : s, ∑ k : s, ∑ x : G, ∑ f : Fin n → G,
    ratioExponent A O j (((g^2)⁻¹ : ℝ) : ℂ) g (Function.Embedding.subtype (· ∈ s)) z
      (.quadratic i k x (List.ofFn f))

include hg in
theorem linear_sum (z : s → ℝ) :
    line A O j s g z = ((WindowLog.linear g A (mean A O j) j ⬝ᵥ fill s z : ℝ) : ℂ) := by
  rw [line,dotProduct,support_sum s _ (by intro i hi; simp [fill,hi])]
  simp only [signed_linear A O j hg,Complex.ofReal_sum,fill_inside]
  rfl

include hg in
theorem block_sum (z : s → ℝ) (n : ℕ) :
    block A O j s g z n =
      ((fill s z ⬝ᵥ (((-(A * actualSymCovariance A O - 1))^(n+1)*A) *ᵥ fill s z) / 2 : ℝ) : ℂ) := by
  rw [block,fill_quadratic]
  simp only [signed A O j hg,dotProduct,Matrix.mulVec,active,Matrix.submatrix_apply,
    Finset.mul_sum,Finset.sum_div,Complex.ofReal_sum]
  rfl

include hg in
theorem convergence (h : ‖A*actualSymCovariance A O - 1‖ < 1) (z : s → ℝ) :
    HasSum (block A O j s g z)
      ((fill s z ⬝ᵥ (((actualSymCovariance A O)⁻¹ - A) *ᵥ fill s z) / 2 : ℝ) : ℂ) := by
  rw [funext (block_sum A O j hg s z)]
  exact Complex.hasSum_ofReal.mpr (WindowLog.quadratic_sum h _)

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.line
#print axioms XuGap.RatioWords.block
#print axioms XuGap.RatioWords.linear_sum
#print axioms XuGap.RatioWords.block_sum
#print axioms XuGap.RatioWords.convergence
