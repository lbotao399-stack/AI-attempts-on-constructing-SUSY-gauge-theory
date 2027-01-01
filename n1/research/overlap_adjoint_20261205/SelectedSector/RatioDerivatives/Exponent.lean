import RatioDerivatives.Physical

/-! Keep both endpoint occurrences in the original complex Gaussian exponent. The coordinate polynomial is independent of the chart variable. -/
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
open ColumnWeights (Precision)
open WeightedWindows (Estimates lossCost)
variable (p : Precision N x t D τ d ρ μ M P T U j W)
  (e : Estimates N x t D τ d σ (R/25) M P T C B K U j O)

omit [Fintype G] [DecidableEq G] in
theorem monomial (q : RatioLabel G I) (z : I → ℝ) :
    ‖((ratioEndpoints q).map fun i => (z i:ℂ)).prod‖ ≤
      1+((ratioEndpoints q).map fun i => (z i)^2).sum := by
  cases q with
  | linear i =>
    simp only [ratioEndpoints,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,Complex.norm_real,Real.norm_eq_abs,List.sum_cons,List.sum_nil,add_zero]
    nlinarith [sq_nonneg (|z i|-1/2),sq_abs (z i)]
  | quadratic i j _ _ =>
    simp only [ratioEndpoints,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,List.sum_cons,List.sum_nil,add_zero]
    nlinarith [sq_nonneg (|z i|-|z j|),sq_abs (z i),sq_abs (z j)]

theorem exponent (q : RatioLabel G I) (z : I → ℝ) (h : priced N x D (P^2)
    (fun w => ratioCoefficient (U w) O (j w) β g loc q)) :
    priced N x D (P^2*(1+((ratioEndpoints q).map fun i => (z i)^2).sum))
      (fun w => ratioExponent (U w) O (j w) β g loc z q) := by
  have u := h.mul (WickJets.constant N x (((ratioEndpoints q).map fun i => (z i:ℂ)).prod))
  rw [add_zero] at u
  refine ⟨u.1,fun i hi => (u.2 i hi).trans ?_⟩
  by_cases zero : P = 0
  · simp [zero]
  have hd : 0 ≤ D^i := by
    have a := (norm_nonneg _).trans (h.2 i hi)
    exact nonneg_of_mul_nonneg_left a (sq_pos_of_ne_zero zero)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (monomial q z) (sq_nonneg P)) hd

end
end XuGap.RatioDerivatives
#print axioms XuGap.RatioDerivatives.monomial
#print axioms XuGap.RatioDerivatives.exponent
