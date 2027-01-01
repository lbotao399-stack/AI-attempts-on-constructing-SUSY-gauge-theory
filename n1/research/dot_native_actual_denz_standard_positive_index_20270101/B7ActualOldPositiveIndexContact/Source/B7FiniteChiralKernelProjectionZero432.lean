import B7ActualOldOriginalChiralIndexConditional432

/-! A finite kernel with no positive chiral component has only negative
chirality; every true projection onto it has zero local positive trace. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem original_kernel_negative_of_positive_zero (M:Op n)
    (hs:∀v:Slot n→ℂ,M*ᵥv=0→M*ᵥ((chir:Op n)*ᵥv)=0)
    (h0:Module.finrank ℂ (originalChiralKernel M 1)=0)
    (v:Slot n→ℂ)(hv:M*ᵥv=0):
    (chir:Op n)*ᵥv= -v:=by
  let w:=v+(chir:Op n)*ᵥv
  have hw:w∈originalChiralKernel M 1:=by
    change w∈LinearMap.ker M.mulVecLin ∧ w∈Module.End.eigenspace (chir:Op n).mulVecLin 1
    rw [LinearMap.mem_ker,Module.End.mem_eigenspace_iff,one_smul]
    constructor
    · change M*ᵥw=0
      unfold w
      rw [Matrix.mulVec_add,hv,hs v hv,add_zero]
    · change (chir:Op n)*ᵥw=w
      unfold w
      rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,actual_chir_sq,Matrix.one_mulVec,add_comm]
  rw [Submodule.finrank_eq_zero.mp h0] at hw
  have hw0:v+(chir:Op n)*ᵥv=0:=hw
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm];exact hw0)

theorem projection_localPlusTrace_zero_negative (P:Op n)
    (h:∀v:Slot n→ℂ,v∈LinearMap.range P.mulVecLin→(chir:Op n)*ᵥv= -v)(x:Site n):
    localPlusTrace P x=0:=by
  have hp:(chir:Op n)*P= -P:=by
    apply Matrix.ext_iff_mulVec.mpr;intro v
    rw [←Matrix.mulVec_mulVec,Matrix.neg_mulVec]
    exact h _ (LinearMap.mem_range_self P.mulVecLin v)
  have he (i:Slot n)(hi:chirSign i=1):P i i=0:=by
    have h:=congrArg (fun M:Op n=>M i i) hp
    rw [actual_chir_diagonal,Matrix.diagonal_mul,hi,one_mul,Matrix.neg_apply] at h
    linear_combination h/2
  unfold localPlusTrace
  apply Finset.sum_eq_zero
  intro b _
  rw [he (x,0,b) (by rfl),he (x,1,b) (by rfl),add_zero]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.original_kernel_negative_of_positive_zero
#print axioms B7ActualOldOriginalObsGauge.projection_localPlusTrace_zero_negative
