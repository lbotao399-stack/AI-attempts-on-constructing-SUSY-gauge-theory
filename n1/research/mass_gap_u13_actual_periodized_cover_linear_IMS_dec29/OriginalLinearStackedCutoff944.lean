import Mathlib

/-! Stacked IMS cutoff error on actual differently gauged patches.
Only the scalar equal norms of each local gauge copy are used.
A bounded-overlap cutoff square-difference provides the block l²
kernel envelope; no assumption that local gauges agree. -/
namespace XuGap
open scoped BigOperators
noncomputable section
variable {I J A E F:Type*} [Fintype I] [Fintype J] [Fintype A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def originalStackedVec944 (K:E→L[ℝ] F) (δ:A→ℝ) (v:A→E):PiLp 2 (fun _ :A=>F):=fun α=>δ α • K (v α)

theorem originalStackedCutoffPoint944
    (K:E→L[ℝ] F) (δ:A→ℝ) (v:A→E) (z:ℝ) (hz:0≤z)
    (hV:∀ α,‖v α‖=z) (D:ℝ) (hD:0≤D)
    (hδ:(∑ α,|δ α|^2)≤D^2):
    ‖originalStackedVec944 K δ v‖≤D*‖K‖*z := by
  have hsq : ‖originalStackedVec944 K δ v‖^2≤(D*‖K‖*z)^2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ :A=>F) (originalStackedVec944 K δ v)]
    calc
      _≤∑ α:A,(|δ α| * (‖K‖*z))^2:=by
        apply Finset.sum_le_sum
        intro α _
        apply pow_le_pow_left₀ (norm_nonneg _)
        change ‖δ α • K (v α)‖≤_
        rw [norm_smul,Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [←hV α]
        exact K.le_opNorm _
      _=(∑ α:A,|δ α|^2)*(‖K‖*z)^2:=by
        simp_rw [mul_pow]
        rw [Finset.sum_mul]
      _≤_:=by
        have h:=mul_le_mul_of_nonneg_right hδ (sq_nonneg (‖K‖*z))
        convert h using 1; ring
  nlinarith [norm_nonneg (originalStackedVec944 K δ v),mul_nonneg (mul_nonneg hD (norm_nonneg K)) hz]

omit [NormedSpace ℝ F] in
theorem originalStackedSchurEnergy944
    (U:I→J→PiLp 2 (fun _ :A=>F)) (w:I→J→ℝ) (z:J→ℝ)
    (hw:∀ i j,0≤w i j) (R C:ℝ) (hR:0≤R)
    (hr:∀ i,∑ j,w i j≤R) (hc:∀ j,∑ i,w i j≤C)
    (hU:∀ i j,‖U i j‖≤w i j*z j):
    ∑ i:I,‖∑ j:J,U i j‖^2≤(R*C)*∑ j:J,(z j)^2 := by
  have hpt(i:I):‖∑ j:J,U i j‖^2≤R*(∑ j:J,w i j*(z j)^2):=by
    have hnorm:‖∑ j:J,U i j‖≤∑ j:J,w i j*z j:=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _=>hU i j)
    have hsq:=pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hCS:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j:J=>Real.sqrt (w i j)) (fun j:J=>Real.sqrt (w i j)*z j)
    have he(j:J):Real.sqrt (w i j)*(Real.sqrt (w i j)*z j)=w i j*z j:=by
      rw [←mul_assoc,Real.mul_self_sqrt (hw i j)]
    simp only [he,mul_pow,Real.sq_sqrt (hw _ _)] at hCS
    exact hsq.trans (hCS.trans (mul_le_mul_of_nonneg_right (hr i)
      (Finset.sum_nonneg fun j _=>mul_nonneg (hw i j) (sq_nonneg _))))
  calc
    _≤∑ i:I,R*∑ j:J,w i j*(z j)^2:=Finset.sum_le_sum fun i _=>hpt i
    _=R*∑ j:J,(∑ i:I,w i j)*(z j)^2:=by
      rw [←Finset.mul_sum,Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _≤R*∑ j:J,C*(z j)^2:=mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)) hR
    _=_:=by rw [←Finset.mul_sum];ring

/-- Different actual gauge copies v_α of the same physical input carry
the same pointwise norms. The stacked commutator therefore obeys the
same row×column energy constant; no patch-count factor. -/
theorem originalStackedCutoffEnergy944 (K:I→J→E→L[ℝ] F)
    (δ:A→I→J→ℝ) (v:A→J→E) (z:J→ℝ)
    (hz:∀ j,0≤z j) (hv:∀ α j,‖v α j‖=z j)
    (D:I→J→ℝ) (hD:∀ i j,0≤D i j)
    (hδ:∀ i j,(∑ α,|δ α i j|^2)≤(D i j)^2)
    (R C:ℝ) (hR:0≤R)
    (hr:∀ i,∑ j,D i j*‖K i j‖≤R)
    (hc:∀ j,∑ i,D i j*‖K i j‖≤C):
    ∑ i:I,‖∑ j:J,originalStackedVec944 (K i j) (fun α=>δ α i j) (fun α=>v α j)‖^2
      ≤(R*C)*∑ j:J,(z j)^2 := by
  refine originalStackedSchurEnergy944 _ (fun i j=>D i j*‖K i j‖) z
    (fun i j=>mul_nonneg (hD i j) (norm_nonneg _)) R C hR hr hc ?_
  intro i j
  exact originalStackedCutoffPoint944 (K i j) (fun α=>δ α i j) (fun α=>v α j)
    (z j) (hz j) (fun α=>hv α j) (D i j) (hD i j) (hδ i j)

#print axioms originalStackedCutoffPoint944
#print axioms originalStackedSchurEnergy944
#print axioms originalStackedCutoffEnergy944
end
end XuGap
