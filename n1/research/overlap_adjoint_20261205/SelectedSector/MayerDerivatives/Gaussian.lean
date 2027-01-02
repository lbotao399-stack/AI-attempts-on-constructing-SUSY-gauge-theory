import MayerDerivatives.Endpoint

/-! Integrate the product of the common positive envelopes against one Gaussian, retaining the endpoint multiplicity matrix. A scalar prefactor may vanish. -/
namespace XuGap.MayerDerivatives
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open Matrix MeasureTheory
open scoped ENNReal
variable {I G Γ : Type} [Fintype I] [DecidableEq I] [Fintype Γ] {K B : ℝ}
  {C : Matrix I I ℝ} {p : RatioLabel G I → ℝ} (lab : Γ ↪ RatioLabel G I)

def Budget (p : RatioLabel G I → ℝ) (K : ℝ) : Prop :=
  (∀ q, 0 ≤ p q) ∧ (∀ q, p q ≤ 1) ∧
    ∀ i, 16*(∑ j, endpointMult (ratioEndpoints (lab j)) i * p (lab j)) ≤ 1/(2*K)

def Bound (C : Matrix I I ℝ) (B : ℝ) (f : (I → ℝ) → ℂ) : Prop :=
  MemLp f 4 (originalGaussianMeasure944 C⁻¹) ∧
    eLpNorm f 4 (originalGaussianMeasure944 C⁻¹) ≤ ENNReal.ofReal B

def total (p : RatioLabel G I → ℝ) (K : ℝ) := ∏ i, Real.exp (2+8*K)*p (lab i)

theorem gaussian (hK : 0 < K) (hc : C.PosDef) (cap : (K • (1 : Matrix I I ℝ)-C).PosSemidef)
    (b : Budget lab p K) (hB : 0 ≤ B) {f : (I → ℝ) → ℂ} (c : Continuous f)
    (h : ∀ z, ‖f z‖ ≤ B * ∏ i, actualRatioEnvelope (ratioEndpoints (lab i)) (p (lab i)) z) :
    Bound C (B*total lab p K) f := by
  let P := fun i => actualRatioEnvelope (ratioEndpoints (lab i)) (p (lab i))
  have n (i z) : 0 ≤ P i z := mul_nonneg (b.1 _) (Real.exp_nonneg _)
  have a (z) : 0 ≤ ∏ i, P i z := Finset.prod_nonneg fun i _ => n i z
  have hinv : C⁻¹ * C = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hc.isUnit)
  have v := originalSelectedRatioFourth944 C C⁻¹ hK hc.inv hinv cap
    (fun i => endpointMult (ratioEndpoints (lab i))) (p ∘ lab) P
    (fun _ _ => endpointMult_nonneg _ _) (fun _ => b.1 _)
    (fun i => selectedRatioEndpointMass (lab i)) b.2.2 n (fun _ _ => le_rfl)
  have d := v.trans (ENNReal.ofReal_le_ofReal (RatioWords.absorb _ (fun i => b.2.1 (lab i)) hK))
  let F := fun z => ((∏ i, P i z : ℝ) : ℂ)
  have e (z) : ‖F z‖ = ∏ i, P i z := by
    change ‖((∏ i, P i z : ℝ):ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (a z)]
  have u : eLpNorm F 4 (originalGaussianMeasure944 C⁻¹) ≤ ENNReal.ofReal (total lab p K) := by
    refine RatioWords.fourth _ _ (Finset.prod_nonneg fun i _ =>
      mul_nonneg (Real.exp_nonneg _) (b.1 _)) ?_
    simp_rw [e]
    exact d
  have q : eLpNorm f 4 (originalGaussianMeasure944 C⁻¹) ≤ ENNReal.ofReal (B*total lab p K) := by
    refine (eLpNorm_mono (g := B • F) fun z => ?_).trans ?_
    · rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hB,e]
      exact h z
    rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg hB,ENNReal.ofReal_mul hB]
    exact mul_le_mul_right u _
  exact ⟨⟨c.aestronglyMeasurable,q.trans_lt ENNReal.ofReal_lt_top⟩,q⟩

end
end XuGap.MayerDerivatives
#print axioms XuGap.MayerDerivatives.Budget
#print axioms XuGap.MayerDerivatives.Bound
#print axioms XuGap.MayerDerivatives.total
#print axioms XuGap.MayerDerivatives.gaussian
