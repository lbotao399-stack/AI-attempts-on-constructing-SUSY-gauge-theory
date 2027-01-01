import RatioWords.Marginal

/-! Real coupling specialization of the native complex coefficient. The full internal list is summed before either active endpoint is contracted. -/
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

include hg in
theorem reciprocal : (((g^2)⁻¹ : ℝ) : ℂ) * (g:ℂ)^2 = 1 := by
  exact_mod_cast inv_mul_cancel₀ (pow_ne_zero 2 hg.ne')

include hg in
theorem signed (loc : I ↪ G) (z : I → ℝ) (i k : I) (n : ℕ) :
    (∑ x : G, ∑ f : Fin n → G,
      ratioExponent A O j (((g^2)⁻¹ : ℝ) : ℂ) g loc z (.quadratic i k x (List.ofFn f))) =
      ((z i * ((((-(A * actualSymCovariance A O - 1))^(n+1)*A) (loc i) (loc k)) * z k) / 2 : ℝ) : ℂ) := by
  have h := layer A (-(A * actualSymCovariance A O - 1)) (loc i) (loc k) n
  rw [neg_neg] at h
  simp only [ratioExponent,ratioCoefficient,ratioEndpoints,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,reciprocal hg,← Finset.sum_mul,← Finset.mul_sum,← Complex.ofReal_sum,h]
  push_cast
  ring

include hg in
theorem signed_linear (loc : I ↪ G) (z : I → ℝ) (i : I) :
    ratioExponent A O j (((g^2)⁻¹ : ℝ) : ℂ) g loc z (.linear i) =
      ((WindowLog.linear g A (mean A O j) j (loc i) * z i : ℝ) : ℂ) := by
  have eq : -(((g^2)⁻¹ : ℝ) : ℂ)*(g:ℂ) = ((-g⁻¹ : ℝ) : ℂ) := by
    push_cast
    have hn : (g:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
    field_simp
  simp only [ratioExponent,ratioCoefficient,ratioEndpoints,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,eq,WindowLog.linear,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    actualFullMean,Matrix.neg_mulVec,mean]

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.reciprocal
#print axioms XuGap.RatioWords.signed
#print axioms XuGap.RatioWords.signed_linear
