import RatioDerivatives.Product

/-! The noncommuting link derivatives act on the scalar entries of the original ordered chain. Coincident positions are retained. -/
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

theorem chain (s : Travel N τ Z) (hd : 0 ≤ D) (u : Edge N x D τ Z V F)
    (a : ∀ i j, priced N x (D*τ i) ((A i j)^2) (fun w => U w i j))
    (i j : G) (l : List G) :
    priced N x (D*τ i) ((actualRatioChain A (-V) i j l)^2)
      (fun w => actualRatioChain (U w) (F w) i j l) := by
  induction l generalizing i with
  | nil => exact a i j
  | cons k l ih =>
    rw [RatioWords.step]
    exact prepend s hd u i k (ih k)

theorem squared (d : G → G → ℝ) (σ : ℝ) (h : 0 ≤ P) (i j : G) :
    (decay d (σ/2) (Real.sqrt P) i j)^2 = decay d σ P i j := by
  rw [decay,decay,mul_pow,Real.sq_sqrt h,pow_two,← Real.exp_add]
  congr 2
  ring

theorem terminal [Fintype G] (u : Bounds d ρ A P) (e : Geometry d)
    (v : ∀ i j, priced N x (B*τ i) (A i j) (fun w => U w i j))
    (hb : 0 ≤ B) (k : B ≤ D) (ht : ∀ i, 0 ≤ τ i) (le : σ ≤ ρ) (l : P ≤ M)
    (i j : G) : priced N x (D*τ i) ((decay d (σ/2) (Real.sqrt M) i j)^2)
      (fun w => U w i j) := by
  apply enlarge (v i j) (mul_nonneg hb (ht _)) (mul_le_mul_of_nonneg_right k (ht _))
  rw [squared d σ (u.cost.trans l)]
  exact (RatioWords.point (u.shrink e le) i j).trans
    (mul_le_mul_of_nonneg_right l (Real.exp_nonneg _))

end
end XuGap.RatioDerivatives
#print axioms XuGap.RatioDerivatives.chain
#print axioms XuGap.RatioDerivatives.squared
#print axioms XuGap.RatioDerivatives.terminal
