import B7ActualOldProjectionIntersectionIndex432
import B7ActualOldOriginalChiralKernelParity432

/-! Exact old finite GW trace-index identity using two Hermitian
projections rather than an assumed normal eigenbasis. The signed
dimension of the actual original Majorana zero-mode chiral kernels is
trace Γ(1−D), with the literal same chirality convention. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open LatticeGap Recon.Flux Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

def halfProj (A:Op n):Op n:=(1/2:ℂ) • (1+A)

theorem halfProj_idempotent (A:Op n)(h:A*A=1):halfProj A*halfProj A=halfProj A:=by
  unfold halfProj
  simp only [mul_smul_comm,smul_mul_assoc,smul_smul,mul_add,add_mul,mul_one,one_mul,h]
  module

theorem halfProj_hermitian (A:Op n)(h:star A=A):star (halfProj A)=halfProj A:=by
  unfold halfProj
  rw [star_smul,star_add,star_one,h,show star (1/2:ℂ)=1/2 by norm_num]

theorem halfProj_fixed (A:Op n)(h:A*A=1):A*halfProj A=halfProj A:=by
  unfold halfProj
  simp only [mul_smul_comm,mul_add,mul_one,h]
  rw [add_comm]

theorem halfProj_range (A:Op n)(h:A*A=1):
    LinearMap.range (halfProj A).mulVecLin=Module.End.eigenspace A.mulVecLin 1:=by
  ext v
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨w,rfl⟩
    change A*ᵥ(halfProj A*ᵥw)=(1:ℂ) • (halfProj A*ᵥw)
    rw [Matrix.mulVec_mulVec,halfProj_fixed A h,one_smul]
  · intro hv
    change A*ᵥv=(1:ℂ) • v at hv
    refine ⟨v,?_⟩
    change halfProj A*ᵥv=v
    unfold halfProj
    rw [Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,hv,one_smul]
    module

theorem halfProj_ker (A:Op n):
    LinearMap.ker (halfProj A).mulVecLin=Module.End.eigenspace A.mulVecLin (-1):=by
  ext v
  rw [LinearMap.mem_ker,Module.End.mem_eigenspace_iff]
  change halfProj A*ᵥv=0 ↔ A*ᵥv=(-1:ℂ) • v
  unfold halfProj
  rw [Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,smul_eq_zero]
  norm_num
  constructor
  · intro hv
    exact eq_neg_of_add_eq_zero_right hv
  · intro hv
    rw [hv,add_neg_cancel]

theorem actual_massless_Dzero_iff (D Q:Op n)
    (hD:D=(1/2:ℂ) • (1-chir*Q))(v:Slot n→ℂ):
    D*ᵥv=0↔Q*ᵥv=(chir:Op n)*ᵥv:=by
  rw [hD,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec,smul_eq_zero]
  norm_num
  constructor
  · intro hv
    have he:=congrArg (fun w:Slot n→ℂ=>(chir:Op n)*ᵥw) (sub_eq_zero.mp hv)
    rw [Matrix.mulVec_mulVec,←mul_assoc,actual_chir_sq,one_mul] at he
    exact he.symm
  · intro hv
    apply sub_eq_zero.mpr
    rw [←Matrix.mulVec_mulVec,hv,Matrix.mulVec_mulVec,actual_chir_sq,Matrix.one_mulVec]

theorem actual_massless_Mzero_iff (D Q:Op n)
    (hD:D=(1/2:ℂ) • (1-chir*Q))(v:Slot n→ℂ):
    ((charge:Op n)*D)*ᵥv=0↔Q*ᵥv=(chir:Op n)*ᵥv:=by
  rw [←Matrix.mulVec_mulVec]
  constructor
  · intro hv
    have hi:Function.Injective ((charge:Op n)*ᵥ·):=Matrix.mulVec_injective_iff_isUnit.mpr actual_charge_isUnit
    apply (actual_massless_Dzero_iff D Q hD v).mp
    apply hi
    change (charge:Op n)*ᵥ(D*ᵥv)=(charge:Op n)*ᵥ0
    rw [hv,Matrix.mulVec_zero]
  · intro hv
    rw [(actual_massless_Dzero_iff D Q hD v).mpr hv,Matrix.mulVec_zero]

theorem actual_massless_plus_intersection (D Q:Op n)(hQ:Q*Q=1)
    (hD:D=(1/2:ℂ) • (1-chir*Q)):
    originalChiralKernel ((charge:Op n)*D) 1=
      LinearMap.range (halfProj (chir:Op n)).mulVecLin ⊓ LinearMap.range (halfProj Q).mulVecLin:=by
  rw [halfProj_range chir actual_chir_sq,halfProj_range Q hQ]
  ext v
  change (v∈LinearMap.ker (((charge:Op n)*D):Op n).mulVecLin ∧ v∈Module.End.eigenspace (chir:Op n).mulVecLin 1) ↔
    (v∈Module.End.eigenspace (chir:Op n).mulVecLin 1 ∧ v∈Module.End.eigenspace Q.mulVecLin 1)
  simp only [LinearMap.mem_ker,Module.End.mem_eigenspace_iff,one_smul]
  change (((charge:Op n)*D)*ᵥv=0 ∧ (chir:Op n)*ᵥv=v) ↔
    ((chir:Op n)*ᵥv=v ∧ Q*ᵥv=v)
  rw [actual_massless_Mzero_iff D Q hD]
  constructor
  · rintro ⟨h1,h2⟩;exact ⟨h2,h1.trans h2⟩
  · rintro ⟨h1,h2⟩;exact ⟨h2.trans h1.symm,h1⟩

theorem actual_massless_minus_intersection (D Q:Op n)
    (hD:D=(1/2:ℂ) • (1-chir*Q)):
    originalChiralKernel ((charge:Op n)*D) (-1)=
      LinearMap.ker (halfProj (chir:Op n)).mulVecLin ⊓ LinearMap.ker (halfProj Q).mulVecLin:=by
  rw [halfProj_ker,halfProj_ker]
  ext v
  change (v∈LinearMap.ker (((charge:Op n)*D):Op n).mulVecLin ∧ v∈Module.End.eigenspace (chir:Op n).mulVecLin (-1)) ↔
    (v∈Module.End.eigenspace (chir:Op n).mulVecLin (-1) ∧ v∈Module.End.eigenspace Q.mulVecLin (-1))
  simp only [LinearMap.mem_ker,Module.End.mem_eigenspace_iff]
  change (((charge:Op n)*D)*ᵥv=0 ∧ (chir:Op n)*ᵥv=(-1:ℂ) • v) ↔
    ((chir:Op n)*ᵥv=(-1:ℂ) • v ∧ Q*ᵥv=(-1:ℂ) • v)
  rw [actual_massless_Mzero_iff D Q hD]
  constructor
  · rintro ⟨h1,h2⟩;exact ⟨h2,h1.trans h2⟩
  · rintro ⟨h1,h2⟩;exact ⟨h2.trans h1.symm,h1⟩

theorem actual_trace_index_generic (D Q:Op n)(hQ:Q*Q=1)(hQs:star Q=Q)
    (hD:D=(1/2:ℂ) • (1-chir*Q)):
    ((chir:Op n)*(1-D)).trace=
      (Module.finrank ℂ (originalChiralKernel ((charge:Op n)*D) 1):ℂ)-
      (Module.finrank ℂ (originalChiralKernel ((charge:Op n)*D) (-1)):ℂ):=by
  let P:=halfProj (chir:Op n)
  let T:=halfProj Q
  have h1:(chir:Op n)*(1-D)=P+T-1:=by
    unfold P T halfProj
    rw [hD,mul_sub,mul_one,mul_smul_comm,mul_sub,mul_one,←mul_assoc chir chir Q,actual_chir_sq,one_mul]
    module
  have hP:=actual_proj_trace_rank P (halfProj_idempotent _ actual_chir_sq)
  have hT:=actual_proj_trace_rank T (halfProj_idempotent _ hQ)
  have hdim:=actual_projection_intersection_index P T (halfProj_hermitian _ actual_chir_star) (halfProj_hermitian _ hQs)
  rw [←actual_massless_plus_intersection D Q hQ hD,←actual_massless_minus_intersection D Q hD] at hdim
  have hc:=congrArg (fun z:ℤ=>(z:ℂ)) hdim
  push_cast at hc
  rw [h1,Matrix.trace_sub,Matrix.trace_add,hP,hT,Matrix.trace_one]
  exact hc.symm

theorem actual_A_trace_index_kernel (U:Config n)(β:ℝ)(h:gaugeDensity β U≠0):
    ((chir:Op n)*(1-overlap U)).trace=
      (Module.finrank ℂ (originalChiralKernel (majoranaMatrix U 0) 1):ℂ)-
      (Module.finrank ℂ (originalChiralKernel (majoranaMatrix U 0) (-1)):ℂ):=by
  have hM:majoranaMatrix U 0=(charge:Op n)*overlap U:=by simp [majoranaMatrix,massive]
  rw [hM]
  apply actual_trace_index_generic (overlap U) (-polarity (wilsonH U))
  · simp [actual_polarity_square β U h]
  · simp [actual_polarity_star β U h]
  · simp [overlap]

theorem actual_P_trace_index_kernel (U:Config n)(β:ℝ)(h:Magnetic.gaugeDensity β U≠0):
    ((chir:Op n)*(1-Magnetic.overlap U)).trace=
      (Module.finrank ℂ (originalChiralKernel (Magnetic.majorana U 0) 1):ℂ)-
      (Module.finrank ℂ (originalChiralKernel (Magnetic.majorana U 0) (-1)):ℂ):=by
  have hM:Magnetic.majorana U 0=(charge:Op n)*Magnetic.overlap U:=by simp [Magnetic.majorana,Magnetic.massive]
  rw [hM]
  apply actual_trace_index_generic (Magnetic.overlap U) (-polarity (Magnetic.wilsonH U))
  · simp [(fluxUnitary n β U h).2]
  · simp [(fluxUnitary n β U h).1]
  · simp [Magnetic.overlap]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_trace_index_kernel
#print axioms B7ActualOldOriginalObsGauge.actual_P_trace_index_kernel
