import Step08ActualAxisSwapBerezin
import Step08ActualAxisPermutationWeight
namespace Paper
open Matrix Complex MeasureTheory
noncomputable section
variable {N : ℕ+}

theorem permuteGauge_swap_involutive (i j : Fin 4) :
    Function.Involutive (permuteGauge (N:=N) (Equiv.swap i j)) := by
  intro U
  funext p
  rcases p with ⟨x,k⟩
  simp only [permuteGauge,Equiv.swap_apply_self]
  rw [permuteSite_swap_involution i j x]

def axisSwapGaugeMeasurableEquiv (i j : Fin 4) : GaugeField N ≃ᵐ GaugeField N where
  toEquiv := ⟨permuteGauge (Equiv.swap i j),permuteGauge (Equiv.swap i j),
    permuteGauge_swap_involutive i j,permuteGauge_swap_involutive i j⟩
  measurable_toFun := (actual_axis_permutation_Haar (Equiv.swap i j)).measurable
  measurable_invFun := (actual_axis_permutation_Haar (Equiv.swap i j)).measurable

/-- Exact weighted source identity under a physical fine-axis transposition.
Zero weight complement is handled without any regularity or inverse. -/
theorem actual_weighted_axisSwap_integral (i j : Fin 4) (w : Weight N)
    (hw : ∀ U, w.density (permuteGauge (Equiv.swap i j) U)=w.density U)
    (K : GaugeField N→Grassmann N→ℂ)
    (hk : ∀ U, Regular U → ∀ A,
      K (permuteGauge (Equiv.swap i j) U) (subst (axisSwapSourceFrame N i j) A)=K U A)
    (O : GaugeField (N*2)→Grassmann N) :
    (∫ U, (w.density U:ℂ)*K (fermionLinks U)
      (subst (axisSwapSourceFrame N i j) (O (permuteGauge (Equiv.swap i j) U))) ∂gaugeMeasure (N*2)) =
    ∫ U, (w.density U:ℂ)*K (fermionLinks U) (O U) ∂gaugeMeasure (N*2) := by
  let F : GaugeField (N*2)→ℂ := fun U => (w.density U:ℂ)*K (fermionLinks U)
    (subst (axisSwapSourceFrame N i j) (O (permuteGauge (Equiv.swap i j) U)))
  have hmp := actual_axis_permutation_Haar (N:=N*2) (Equiv.swap i j)
  have hemb : MeasurableEmbedding (permuteGauge (N:=N*2) (Equiv.swap i j)) :=
    (axisSwapGaugeMeasurableEquiv i j).measurableEmbedding
  calc
    _ = ∫ U, F (permuteGauge (Equiv.swap i j) U) ∂gaugeMeasure (N*2) := (hmp.integral_comp hemb F).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro U
      dsimp only [F]
      rw [hw,permuteGauge_swap_involutive]
      by_cases h : w.density U=0
      · simp [h]
      · rw [actual_fermionLinks_permutation,hk _ (w.regular U h)]

/-- Actual full bare normalized-Haar lattice integral, same selected regulator. -/
theorem actual_latticeIntegral_axisSwap (i j : Fin 4) (h : i≠j) (β : ℝ)
    {c : SU2→ℝ} (hc : IsCutoff c) (O : GaugeField (N*2)→Grassmann N) :
    latticeIntegral β c (fun U=>subst (axisSwapSourceFrame N i j)
      (O (permuteGauge (Equiv.swap i j) U)))=latticeIntegral β c O := by
  let w := wilsonFamily N β hc
  have hw : ∀ U,w.density (permuteGauge (Equiv.swap i j) U)=w.density U :=
    actual_axis_permutation_wilsonWeight (Equiv.swap i j) β hc
  exact actual_weighted_axisSwap_integral i j w hw
    (fun U A=>berezinOn (gaussianOn (onSpin chargeConj*overlap (opposite N) U)*A))
    (fun U hU A=>actual_axisSwap_centered_berezin i j h ((N.val/2:ℕ):ZMod N.val) U hU A) O

theorem actual_expectation_axisSwap (i j : Fin 4) (h : i≠j) (β : ℝ)
    {c : SU2→ℝ} (hc : IsCutoff c) (O : GaugeField (N*2)→Grassmann N) :
    expectation β c (fun U=>subst (axisSwapSourceFrame N i j)
      (O (permuteGauge (Equiv.swap i j) U)))=expectation β c O := by
  unfold expectation
  rw [actual_latticeIntegral_axisSwap i j h β hc O]

/-- Literal same negative-fibre contact kernel under the diagonal frame. -/
def axisSwapPairFrame (N : ℕ+) (i j : Fin 4) :
    Matrix (Component N⊕Component N) (Component N⊕Component N) ℂ :=
  fromBlocks (axisSwapSourceFrame N i j) 0 0 (axisSwapSourceFrame N i j)

theorem axisSwapPairFrame_det (i j : Fin 4) (h : i≠j) : det (axisSwapPairFrame N i j)=1 := by
  unfold axisSwapPairFrame
  rw [det_fromBlocks_zero₂₁,axisSwapSourceFrame_det i j h,mul_one]

theorem actual_axisSwap_pair_kernel (i j : Fin 4) (h : i≠j) (d : ZMod N.val)
    (U : GaugeField N) (hU : Regular U) :
    (axisSwapPairFrame N i j)ᵀ*kernel (fun _=>d) U*axisSwapPairFrame N i j=
      kernel (fun _=>d) (permuteGauge (Equiv.swap i j) U) := by
  let R := axisSwapSourceFrame N i j
  let C : FieldOp N := onSpin chargeConj
  let D := overlap (fun _=>d) U
  let Dr := overlap (fun _=>d) (permuteGauge (Equiv.swap i j) U)
  have hc : Rᵀ*C*R=C := axisSwapSourceFrame_charge i j h
  have hd : Rᵀ*(C*D)*R=C*Dr := by
    have hD := axisSwap_charge_operator_congr i j h (overlap (fun _=>d) U)
    rw [actualOverlap_axisSwap i j h d U hU] at hD
    exact hD.symm
  change (fromBlocks R 0 0 R)ᵀ*fromBlocks (-C) C C (C*(D-1))*fromBlocks R 0 0 R =
    fromBlocks (-C) C C (C*(Dr-1))
  rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [transpose_zero,zero_mul,mul_zero,zero_add,add_zero,mul_neg,neg_mul,neg_zero,hc]
  have hbot : Rᵀ*(C*(D-1))*R=C*(Dr-1) := by simp only [mul_sub,sub_mul,mul_one,hd,hc]
  rw [hbot]

theorem actual_axisSwap_contact_fiber (i j : Fin 4) (h : i≠j) (d : ZMod N.val)
    (U : GaugeField N) (hU : Regular U) (A : Grassmann N) :
    fiber (fun _=>d) (permuteGauge (Equiv.swap i j) U) (subst (axisSwapSourceFrame N i j) A)=fiber (fun _=>d) U A := by
  have hb := berezin_change (actual_axisSwap_pair_kernel i j h d U hU)
    (axisSwapPairFrame_det i j h) (subst first A)
  rw [subst_comp] at hb
  have hf : (first : Matrix (Component N) (Component N⊕Component N) ℂ)*axisSwapPairFrame N i j=
      axisSwapSourceFrame N i j*first := by
    unfold axisSwapPairFrame
    exact (first_mul (axisSwapSourceFrame N i j) 0 (axisSwapSourceFrame N i j)).symm
  rw [hf] at hb
  have hs := subst_comp (axisSwapSourceFrame N i j) (first : Matrix (Component N) (Component N⊕Component N) ℂ) A
  change berezinOn (gaussianOn (kernel (fun _=>d) (permuteGauge (Equiv.swap i j) U))*
    subst first (subst (axisSwapSourceFrame N i j) A))=_
  exact (congrArg (fun y=>berezinOn (gaussianOn (kernel (fun _=>d) (permuteGauge (Equiv.swap i j) U))*y)) hs).trans hb

theorem actual_original_contact_axisSwap (i j : Fin 4) (h : i≠j) (d : ZMod N.val) (β : ℝ)
    {c : SU2→ℝ} (hc : IsCutoff c) (O : GaugeField (N*2)→Grassmann N) :
    (original (fun _=>d) (wilsonFamily N β hc)).value
      (fun U=>subst (axisSwapSourceFrame N i j) (O (permuteGauge (Equiv.swap i j) U)))=
    (original (fun _=>d) (wilsonFamily N β hc)).value O := by
  let w := wilsonFamily N β hc
  have hw : ∀ U,w.density (permuteGauge (Equiv.swap i j) U)=w.density U :=
    actual_axis_permutation_wilsonWeight (Equiv.swap i j) β hc
  exact actual_weighted_axisSwap_integral i j w hw (fun U A=>fiber (fun _=>d) U A)
    (fun U hU A=>actual_axisSwap_contact_fiber i j h d U hU A) O

#print axioms actual_weighted_axisSwap_integral
#print axioms actual_latticeIntegral_axisSwap
#print axioms actual_expectation_axisSwap
#print axioms axisSwapPairFrame_det
#print axioms actual_axisSwap_pair_kernel
#print axioms actual_axisSwap_contact_fiber
#print axioms actual_original_contact_axisSwap
end
end Paper
