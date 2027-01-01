import RatioDerivatives.Inputs

/-! A single physical envelope pays for the extra derivative factors and for every ordered intermediate read. -/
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
open WindowJets (discrepancy)
open ActualSelectedWindowMean851 (actualFullMean)
open RatioSupport (uniform separation start)
open ActualNativeFaceSelectorBall851 (Site)
variable [Fintype G] [DecidableEq G] {O : NativeWindowRoster G} {m : ℕ} [NeZero m]
    {g g₀ c D₀ : ℝ} {β : ℂ} (π : G → Site m) (loc : I ↪ G)
variable {μ r : ℝ} {W : Matrix G G ℝ}

open WeightedWindows (lossCost)
def original (σ R P B C : ℝ) := C*(C*P*lossCost σ (R/25) P B C)
def extra (N : ℕ) (H P B C : ℝ) := Real.sqrt ((1+2^N*H)*|original 1 0 P B C|)

theorem separate (σ R P B C : ℝ) : original σ R P B C =
    original 1 0 P B C * Real.exp (-(3*σ)*(R/25)) := by
  simp only [original,lossCost,WindowJets.loss,zero_div,mul_zero,Real.exp_zero]
  ring

theorem allowance (N : ℕ) (hσ : 0 < σ) (hr : 0 ≤ R) (hp : 0 ≤ P) (hh : 0 ≤ H)
    (B C : ℝ) :
    (1+2^N*H) * original σ R P B C ≤
      (P+1)*discrepancy (σ/2) (R/25) (P+1) (extra N H P B C) := by
  have b : 0 ≤ (1+2^N*H) * |original 1 0 P B C| := by positivity
  rw [separate,← mul_assoc,RatioWords.identity,mul_pow,extra,Real.sq_sqrt b,
    pow_two (Real.exp _),← Real.exp_add,mul_comm (Real.exp _)]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
  · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : 0 ≤ 1+2^N*H)).trans
      (le_mul_of_one_le_left b (one_le_pow₀ (by linarith)))
  nlinarith only [mul_nonneg hσ.le hr]

theorem covers (N : ℕ) (hσ : 0 < σ) (hr : 0 ≤ R) (hp : 0 ≤ P) (hh : 0 ≤ H)
    (B C : ℝ) :
    let W := (P+1)*discrepancy (σ/2) (R/25) (P+1) (extra N H P B C)
    original σ R P B C ≤ W ∧ 2^N*(original σ R P B C*H) ≤ W := by
  intro W
  have w : 0 ≤ W := by unfold W; rw [RatioWords.identity]; positivity
  have t := allowance N hσ hr hp hh B C
  by_cases g : 0 ≤ original σ R P B C
  · have e := mul_nonneg (by positivity : 0 ≤ 2^N*H) g
    constructor <;> linarith only [t,e,g]
  exact ⟨(le_of_not_ge g).trans w,(mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge g) hh)).trans w⟩

end
end XuGap.RatioDerivatives
#print axioms XuGap.RatioDerivatives.original
#print axioms XuGap.RatioDerivatives.extra
#print axioms XuGap.RatioDerivatives.separate
#print axioms XuGap.RatioDerivatives.allowance
#print axioms XuGap.RatioDerivatives.covers
