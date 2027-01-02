import RatioWords.Fourth

/-! The native complex ratios, with no independence assumption on their endpoints, evaluated against a single real Gaussian. -/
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
variable [Fintype I] [DecidableEq I] [Fintype Γ] (lab : Γ ↪ RatioLabel G I)
open MeasureTheory
open scoped ENNReal
variable {C : Matrix I I ℝ}

omit [Fintype Γ] [Fintype I] [DecidableEq I] in
theorem continuous (γ : Γ) : Continuous (selectedRatioMayer A O j β g loc lab γ) := by
  unfold selectedRatioMayer ratioExponent
  cases lab γ <;> simp only [ratioEndpoints,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    <;> fun_prop

omit [Fintype Γ] in
theorem envelope (γ : Γ) :
    Measurable (selectedRatioF0 A O j β g loc lab γ) ∧
    ∀ z, 0 ≤ selectedRatioF0 A O j β g loc lab γ z := by
  unfold selectedRatioF0 actualRatioEnvelope
  exact ⟨by fun_prop,fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le⟩

theorem joint (hK : 0 < K) (hc : C.PosDef) (bound : (K • (1 : Matrix I I ℝ) - C).PosSemidef)
    (h : Small A O j β g loc lab K) :
    (∫⁻ z, ENNReal.ofReal (‖∏ γ, selectedRatioMayer A O j β g loc lab γ z‖^4)
      ∂originalGaussianMeasure944 C⁻¹) ≤
      ENNReal.ofReal ((∏ γ, Real.exp (2+8*K) * ratioPrice A O j β g loc (lab γ))^4) := by
  let x := fun γ => ratioPrice A O j β g loc (lab γ)
  let F := fun γ z => ‖selectedRatioMayer A O j β g loc lab γ z‖
  have hinv : C⁻¹ * C = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hc.isUnit)
  have v := originalSelectedRatioFourth944 C C⁻¹ hK hc.inv hinv bound
    (fun γ => endpointMult (ratioEndpoints (lab γ))) x F
    (fun _ _ => endpointMult_nonneg _ _) (fun _ => Real.sqrt_nonneg _)
    (fun γ => selectedRatioEndpointMass (lab γ)) h.2
    (fun _ _ => norm_nonneg _) (selectedRatioF0_bound A O j β g loc lab h.1)
  simp_rw [norm_prod]
  exact v.trans (ENNReal.ofReal_le_ofReal (absorb x h.1 hK))

theorem fourth_bound (hK : 0 < K) (hc : C.PosDef) (bound : (K • (1 : Matrix I I ℝ) - C).PosSemidef)
    (h : Small A O j β g loc lab K) :
    eLpNorm (fun z => ∏ γ, selectedRatioMayer A O j β g loc lab γ z) 4
      (originalGaussianMeasure944 C⁻¹) ≤
      ENNReal.ofReal (∏ γ, Real.exp (2+8*K) * ratioPrice A O j β g loc (lab γ)) :=
  fourth _ _ (Finset.prod_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))
    (joint lab hK hc bound h)

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.continuous
#print axioms XuGap.RatioWords.envelope
#print axioms XuGap.RatioWords.joint
#print axioms XuGap.RatioWords.fourth_bound
