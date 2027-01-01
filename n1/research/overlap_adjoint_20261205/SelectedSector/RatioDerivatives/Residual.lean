import RatioDerivatives.Chain

/-! An exponential of half the Schur distance pays for every relocation of the derivative origin along a residual edge. -/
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

theorem residual [Fintype G] (u : Bounds d (2*σ) A P)
    (v : ∀ i k, priced N x (B*τ i) (A i k) (fun w => F w i k))
    (hb : 0 ≤ B) (k : B ≤ D) (ht : ∀ i, 0 ≤ τ i) (hc : 0 ≤ C)
    (l : 2^N*(P*C) ≤ Q) :
    Edge N x D τ (toll d σ C) (decay d (σ/2) (Real.sqrt Q)) F := by
  intro i j
  have w := mul_nonneg (by positivity : 0 ≤ (2:ℝ)^N) (mul_nonneg u.cost hc)
  refine ⟨A i j,enlarge (v i j) (mul_nonneg hb (ht _))
    (mul_le_mul_of_nonneg_right k (ht _)) le_rfl,?_⟩
  rw [squared d σ (w.trans l)]
  calc
    _ ≤ 2^N*(decay d (2*σ) P i j*toll d σ C i j) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (RatioWords.point u i j)
        (mul_nonneg hc (Real.exp_nonneg _))) (by positivity)
    _ = (2^N*(P*C))*Real.exp (-σ*d i j) := by
      rw [decay,toll,mul_mul_mul_comm P,← Real.exp_add]
      rw [show -(2*σ)*d i j + σ*d i j = -σ*d i j by ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right l (Real.exp_nonneg _)

theorem coefficient {f : E → ℝ} {z : ℂ} (h : priced N x D P f) (le : ‖z‖*P ≤ Q)
    (hd : 0 ≤ D) : priced N x D Q (fun w => z*(f w:ℂ)) := by
  have b := (WickJets.constant N x z).mul (KernelJets.toComplex x h)
  rw [zero_add] at b
  exact b.enlarge hd le_rfl ((norm_nonneg _).trans b.value) le

end
end XuGap.RatioDerivatives
#print axioms XuGap.RatioDerivatives.residual
#print axioms XuGap.RatioDerivatives.coefficient
