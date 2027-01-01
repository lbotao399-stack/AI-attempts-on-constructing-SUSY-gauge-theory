import Step05ActualNativeStationaryAugmentedReceiver432
/-! Exact energy difference on the original ungauge-fixed
semidefinite quadratic form, at a supplied true stationary point.
No strict uniqueness along the gauge kernel. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix BigOperators
variable {I:Type}[Fintype I][DecidableEq I]

theorem rawTopNativeSemidefStationaryEnergy432(Q:Matrix I I ℝ)(b v:I→ℝ)
    (hQ:Q.PosSemidef)(hv:Q*ᵥv=b)(w:I→ℝ):
    rawTopNativeAugmentedEnergy432 Q b w-rawTopNativeAugmentedEnergy432 Q b v=
      (1/2)*((w-v)⬝ᵥ(Q*ᵥ(w-v))) ∧
      0≤rawTopNativeAugmentedEnergy432 Q b w-rawTopNativeAugmentedEnergy432 Q b v:=by
  have hsym:Qᵀ=Q:=by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  have hcross:v⬝ᵥ(Q*ᵥw)=b⬝ᵥw:=by
    rw [dotProduct_mulVec,←mulVec_transpose,hsym,hv]
  have h:rawTopNativeAugmentedEnergy432 Q b w-rawTopNativeAugmentedEnergy432 Q b v=
      (1/2)*((w-v)⬝ᵥ(Q*ᵥ(w-v))):=by
    unfold rawTopNativeAugmentedEnergy432
    simp only [Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,hv,hcross]
    rw [dotProduct_comm w b,dotProduct_comm b v]
    ring
  exact ⟨h,by rw [h]; exact mul_nonneg (by norm_num) (by simpa using hQ.dotProduct_mulVec_nonneg (w-v))⟩

theorem rawTopNativeP2LinearReadAdjoint432{I K:Type}[Fintype I][Fintype K]
    (D:Matrix K I ℝ)(β:K→ℝ)(p:I→ℝ)(κ:ℝ):
    κ*(β⬝ᵥ(D*ᵥp))=(κ • (Dᵀ*ᵥβ))⬝ᵥp:=by
  rw [dotProduct_mulVec,←mulVec_transpose]
  simp [dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSemidefStationaryEnergy432
