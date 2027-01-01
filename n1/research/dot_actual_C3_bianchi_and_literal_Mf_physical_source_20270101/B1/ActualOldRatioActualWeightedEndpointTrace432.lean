import ActualOldRatioActualEndpointTraceMajorant432

/-! Same actual distinct ordered ratio labels with true
positive structural/path weights. Weight multiplies the
absolute exponent, not the original signed coefficient.
Actual repeated endpoint multiplicities retained.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualRatioEndpointEnvelope851
  XuGap.ActualSelectedWindowMean851 XuGap.ActualPhysicalWindowResidual851 Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I G Γ:Type}[Fintype I][DecidableEq I][Fintype G][DecidableEq G][Fintype Γ]
variable (A:Matrix G G ℝ)(O:NativeWindowRoster G)(src:G→ℝ)
variable (β:ℂ)(g:ℝ)(loc:I↪G)(lab:Γ↪RatioLabel G I)
variable (w:Γ→ℝ)(hw:∀γ,0≤w γ)
local notation "x" γ=>ratioPrice A O src β g loc (lab γ)

def actualOldRatioWeightedTraceConstant432:ℝ:=
  (1/2)*∑γ:Γ,w γ*actualOldRatioLinearGate432(lab γ)*(x γ)^2

def actualOldRatioWeightedTraceDiag432(i:I):ℝ:=
  (1/2)*∑γ:Γ,w γ*endpointMult(ratioEndpoints(lab γ)) i*(x γ)^2

theorem actualOldRatioWeightedTraceDiagNonneg432(i:I):
    0≤actualOldRatioWeightedTraceDiag432 A O src β g loc lab w i:=by
  unfold actualOldRatioWeightedTraceDiag432
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg (fun γ _=>mul_nonneg
    (mul_nonneg (hw γ) (endpointMult_nonneg _ _)) (sq_nonneg _))

theorem actualOldRatioWeightedTraceExponentBound432(z:I→ℝ):
    (∑γ:Γ,w γ*‖ratioExponent A O src β g loc z (lab γ)‖)≤
      actualOldRatioWeightedTraceConstant432 A O src β g loc lab w+
      ∑i:I,actualOldRatioWeightedTraceDiag432 A O src β g loc lab w i*(z i)^2:=by
  calc
    _≤∑γ:Γ,w γ*((1/2)*(x γ)^2*(actualOldRatioLinearGate432(lab γ)+
      ((ratioEndpoints(lab γ)).map fun i=>(z i)^2).sum)):=
      Finset.sum_le_sum fun γ _=>mul_le_mul_of_nonneg_left
        (actualOldRatioEndpointTraceOne432 A O src β g loc (lab γ) z) (hw γ)
    _=_:=by
      unfold actualOldRatioWeightedTraceConstant432 actualOldRatioWeightedTraceDiag432
      simp_rw [←actualEndpointQuadratic,mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm (s:=(Finset.univ:Finset I))]
      congr 1
      · apply Finset.sum_congr rfl;intro γ _;ring
      · apply Finset.sum_congr rfl;intro γ _
        apply Finset.sum_congr rfl;intro i _;ring

theorem actualOldRatioWeightedTraceDiagPrice432
    (hSmall:∀γ:Γ,x γ≤1)(i:I):
    actualOldRatioWeightedTraceDiag432 A O src β g loc lab w i≤
      (1/2)*∑γ:Γ,w γ*endpointMult(ratioEndpoints(lab γ)) i*x γ:=by
  unfold actualOldRatioWeightedTraceDiag432
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro γ _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw γ) (endpointMult_nonneg _ _))
  simpa [pow_two] using mul_le_mul_of_nonneg_left (hSmall γ) (Real.sqrt_nonneg _)

/-- Exact TRACE bound by weighted actual coefficient mass,
not count of ambient coordinates. x² can then be replaced
by the actual original weighted positive x-price when x≤1. -/
theorem actualOldRatioWeightedTraceSumCoefficient432:
    (∑i:I,actualOldRatioWeightedTraceDiag432 A O src β g loc lab w i)≤
      ∑γ:Γ,w γ*(x γ)^2:=by
  unfold actualOldRatioWeightedTraceDiag432
  rw [←Finset.mul_sum,Finset.sum_comm]
  have h (γ:Γ):
      (∑i:I,w γ*endpointMult(ratioEndpoints(lab γ)) i*(x γ)^2)=
        w γ*(∑i:I,endpointMult(ratioEndpoints(lab γ)) i)*(x γ)^2:=by
    simp [Finset.mul_sum,Finset.sum_mul]
  simp_rw [h,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro γ _
  have hm:=selectedRatioEndpointMass (lab γ)
  have he:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (hw γ)) (sq_nonneg (x γ))
  exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans_eq (by ring)

theorem actualOldRatioWeightedTraceSumPrice432(hSmall:∀γ:Γ,x γ≤1):
    (∑i:I,actualOldRatioWeightedTraceDiag432 A O src β g loc lab w i)≤
      ∑γ:Γ,w γ*x γ:=by
  apply (actualOldRatioWeightedTraceSumCoefficient432 A O src β g loc lab w hw).trans
  apply Finset.sum_le_sum
  intro γ _
  apply mul_le_mul_of_nonneg_left _ (hw γ)
  simpa [pow_two] using mul_le_mul_of_nonneg_left (hSmall γ) (Real.sqrt_nonneg _)

end
end Step17Source.Occupied.Marked
