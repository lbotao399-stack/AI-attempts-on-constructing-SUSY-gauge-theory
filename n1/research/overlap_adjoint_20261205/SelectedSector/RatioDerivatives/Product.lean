import RootedRatios.Actual

/-! Move every differentiated tail to the preceding origin. One factor of two per derivative on the new edge restores the same rate at every chain length. -/
namespace XuGap.RatioDerivatives
noncomputable section
open scoped BigOperators

open WickJets (priced)
open WindowJets (decay Geometry Bounds)
open WeightedWindows (Travel toll)
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {G I : Type} {N : ℕ} {D B C M P Q T H K L σ ρ t R : ℝ}
  {τ : G → ℝ} {d : G → G → ℝ} {Z A V : Matrix G G ℝ}
  {U F : E → Matrix G G ℝ} {j : E → G → ℝ}

theorem enlarge {f : E → ℝ} (u : priced N x D P f) (h : 0 ≤ D)
    (k : D ≤ B) (e : P ≤ Q) : priced N x B Q f := by
  have a := (norm_nonneg _).trans (WindowJets.cost u)
  refine ⟨u.1,fun i hi => (u.2 i hi).trans ?_⟩
  exact mul_le_mul (pow_le_pow_left₀ h k i) e a (pow_nonneg (h.trans k) i)

theorem restore {f : E → ℝ} (u : priced N x (D+D) P f) (h : 0 ≤ D)
    (le : 2^N * P ≤ Q) : priced N x D Q f := by
  have a := (norm_nonneg _).trans (WindowJets.cost u)
  refine ⟨u.1,fun i hi => (u.2 i hi).trans ?_⟩
  rw [← mul_two,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) a).trans le) (pow_nonneg h i)

def Edge (N : ℕ) (x : E) (D : ℝ) (τ : G → ℝ) (Z V : Matrix G G ℝ)
    (F : E → Matrix G G ℝ) : Prop :=
  ∀ i k, ∃ P, priced N x (D*τ i) P (fun w => F w i k) ∧
    2^N*(P*Z i k) ≤ V i k ^ 2

theorem prepend (s : Travel N τ Z) (hd : 0 ≤ D) (u : Edge N x D τ Z V F)
    (i k : G) {f : E → ℝ} (v : priced N x (D*τ k) (B^2) f) :
    priced N x (D*τ i) ((V i k * B)^2) (fun w => -(F w i k) * f w) := by
  obtain ⟨P,h,e⟩ := u i k
  apply restore (KernelJets.multiply (WindowJets.negative h) (s.source hd le_rfl i k v))
    (mul_nonneg hd (s.nn i))
  rw [mul_pow]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right e (sq_nonneg B))

end
end XuGap.RatioDerivatives
#print axioms XuGap.RatioDerivatives.enlarge
#print axioms XuGap.RatioDerivatives.restore
#print axioms XuGap.RatioDerivatives.Edge
#print axioms XuGap.RatioDerivatives.prepend
