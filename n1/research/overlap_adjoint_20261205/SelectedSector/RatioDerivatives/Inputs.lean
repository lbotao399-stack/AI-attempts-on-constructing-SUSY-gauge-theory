import RatioDerivatives.Residual

/-! Joint entry bounds before summing. The physical precision is on the right of the residual chain. The affine force uses the original transposed mean. -/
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

structure Inputs (N : ℕ) (x : E) (t D : ℝ) (τ : G → ℝ) (d : G → G → ℝ)
    (σ R M B T : ℝ) (U : E → Matrix G G ℝ) (j : E → G → ℝ) (O : NativeWindowRoster G) : Prop where
  rate : 0 ≤ D
  scale : 0 ≤ t
  small : t ≤ 1
  source : 0 ≤ T
  weight : ∀ i, 0 ≤ τ i
  linear : ∀ i, priced N x (D*τ i) (t*(M*discrepancy σ (R/25) M B*T))
    (fun w => (U w *ᵥ actualFullMean (U w) O (j w) + j w) i)
  quadratic : ∀ i k l, priced N x (D*τ i)
    ((actualRatioChain (decay d (σ/2) (Real.sqrt M))
      (-decay d (σ/2) (Real.sqrt (M*discrepancy σ (R/25) M B))) i k l)^2)
    (fun w => actualRatioChain (U w) (U w * actualSymCovariance (U w) O - 1) i k l)

variable (v : Inputs N x t D τ (separation π) σ R M B T U j O)
    (hc : 0 < c) (h0 : 0 < g₀) (hg : c*g₀ ≤ g)
    (hβ : ‖β*(g:ℂ)^2‖ ≤ D₀) (hs : g₀⁻¹ * Real.exp (-(σ/50)*R) ≤ 1)

include v hc h0 hg hβ hs in
theorem price (q : RatioLabel G I) :
    priced N x (D*τ (loc (start q))) ((uniform π loc σ R D₀ c M B T q)^2)
      (fun w => ratioCoefficient (U w) O (j w) β g loc q) := by
  have hd := (norm_nonneg _).trans hβ
  cases q with
  | linear i =>
    apply coefficient (v.linear (loc i)) _ (mul_nonneg v.rate (v.weight _))
    have b := RatioSupport.linPrice (M:=M) (B:=B) hc h0 hg hβ hs v.scale v.small v.source
    rw [← Real.sq_sqrt (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans
      (WindowJets.cost (v.linear (loc i)))))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) b _
  | quadratic i k y l =>
    apply coefficient (v.quadratic (loc i) (loc k) (y::l)) _ (mul_nonneg v.rate (v.weight _))
    rw [RatioSupport.residual,uniform,RatioSupport.envelope,mul_pow,Real.sq_sqrt hd]
    exact mul_le_mul_of_nonneg_right (RatioWords.scale hc h0 hg hβ).2 (sq_nonneg _)

end
end XuGap.RatioDerivatives
#print axioms XuGap.RatioDerivatives.Inputs
#print axioms XuGap.RatioDerivatives.price
