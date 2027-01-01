import B7FiniteChiralKernelProjectionZero432

/-! Positive-chiral kernel projection has actual global plus trace equal
to its finite rank, not a per-site dimension bound. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem original_kernel_positive_of_negative_zero (M:Op n)
    (hs:∀v:Slot n→ℂ,M*ᵥv=0→M*ᵥ((chir:Op n)*ᵥv)=0)
    (h0:Module.finrank ℂ (originalChiralKernel M (-1))=0)
    (v:Slot n→ℂ)(hv:M*ᵥv=0):
    (chir:Op n)*ᵥv=v:=by
  let w:=v-(chir:Op n)*ᵥv
  have hw:w∈originalChiralKernel M (-1):=by
    change w∈LinearMap.ker M.mulVecLin ∧ w∈Module.End.eigenspace (chir:Op n).mulVecLin (-1)
    rw [LinearMap.mem_ker,Module.End.mem_eigenspace_iff,neg_smul,one_smul]
    constructor
    · change M*ᵥw=0
      unfold w
      rw [Matrix.mulVec_sub,hv,hs v hv,sub_self]
    · change (chir:Op n)*ᵥw= -w
      unfold w
      rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,actual_chir_sq,Matrix.one_mulVec]
      abel
  rw [Submodule.finrank_eq_zero.mp h0] at hw
  have hw0:v-(chir:Op n)*ᵥv=0:=hw
  exact (sub_eq_zero.mp hw0).symm

theorem projection_globalPlusTrace_eq_trace_positive (P:Op n)
    (h:∀v:Slot n→ℂ,v∈LinearMap.range P.mulVecLin→(chir:Op n)*ᵥv=v):
    (∑x:Site n,localPlusTrace P x)=P.trace:=by
  have hp:(chir:Op n)*P=P:=by
    apply Matrix.ext_iff_mulVec.mpr;intro v
    rw [←Matrix.mulVec_mulVec]
    exact h _ (LinearMap.mem_range_self P.mulVecLin v)
  have he (i:Slot n)(hi:chirSign i= -1):P i i=0:=by
    have hh:=congrArg (fun M:Op n=>M i i) hp
    rw [actual_chir_diagonal,Matrix.diagonal_mul,hi,neg_one_mul] at hh
    linear_combination -hh/2
  unfold Matrix.trace Matrix.diag
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  conv_rhs => rw [Fintype.sum_prod_type,Fin.sum_univ_four]
  unfold localPlusTrace
  have h2(b:Fin 3):P (x,2,b) (x,2,b)=0:=he _ (by rfl)
  have h3(b:Fin 3):P (x,3,b) (x,3,b)=0:=he _ (by rfl)
  simp only [h2,h3,Finset.sum_const_zero,add_zero,Finset.sum_add_distrib]

theorem projection_globalPlusTrace_rank_positive (P:Op n)(hp:P*P=P)
    (h:∀v:Slot n→ℂ,v∈LinearMap.range P.mulVecLin→(chir:Op n)*ᵥv=v):
    (∑x:Site n,localPlusTrace P x)=(Module.finrank ℂ (LinearMap.range P.mulVecLin):ℂ):=by
  rw [projection_globalPlusTrace_eq_trace_positive P h,actual_proj_trace_rank P hp]
  rfl
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.original_kernel_positive_of_negative_zero
#print axioms B7ActualOldOriginalObsGauge.projection_globalPlusTrace_rank_positive
