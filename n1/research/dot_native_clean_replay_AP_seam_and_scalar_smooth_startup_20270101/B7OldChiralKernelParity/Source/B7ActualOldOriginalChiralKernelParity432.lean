import B7ActualOldQuaternionicKernelParity432

/-! Actual original physical Majorana chiral kernel is stable under the
original signed spin conjugation J. Each positive/negative chirality
kernel therefore has even complex dimension, for actual A or magnetic P. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2SpinReality XuGap.ActualU2VacuumSign XuGap.ActualU2JDet
open LatticeGap LatticeDag.RealWords
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem actual_star_mulVec (A:Op n)(v:Slot n→ℂ):
    star (A*ᵥv)=(A.map (starRingEnd ℂ))*ᵥstar v:=by
  funext i
  simp [Matrix.mulVec,dotProduct,star_sum,star_mul,Matrix.map_apply,mul_comm]

def actualSpinAnti:(Slot n→ℂ)→ₛₗ[starRingEnd ℂ](Slot n→ℂ) where
  toFun v:=(J:Op n)*ᵥstar v
  map_add' v w:=by rw [star_add,Matrix.mulVec_add]
  map_smul' c v:=by
    change (J:Op n)*ᵥstar (c • v)=star c • ((J:Op n)*ᵥstar v)
    rw [star_smul,Matrix.mulVec_smul]

theorem actualSpinAnti_sq (v:Slot n→ℂ):
    actualSpinAnti (actualSpinAnti v)= -v:=by
  change (J:Op n)*ᵥstar ((J:Op n)*ᵥstar v)= -v
  have hj:(J:Op n).map (starRingEnd ℂ)=J:=J_real
  rw [actual_star_mulVec,hj,star_star,Matrix.mulVec_mulVec,J_square,Matrix.neg_mulVec,Matrix.one_mulVec]

theorem actual_quat_conj_commute (A:Op n)(h:A.map (starRingEnd ℂ)*J=J*A):
    A*J=J*A.map (starRingEnd ℂ):=by
  have hh:=congrArg (fun X:Op n=>X.map (starRingEnd ℂ)) h
  have hj:(J:Op n).map (starRingEnd ℂ)=J:=J_real
  rw [Matrix.map_mul,Matrix.map_mul,hj] at hh
  have hA:(A.map (starRingEnd ℂ)).map (starRingEnd ℂ)=A:=by
    ext i j
    simp [Matrix.map_apply]
  rw [hA] at hh
  exact hh

theorem actualSpinAnti_commute (A:Op n)(h:A.map (starRingEnd ℂ)*J=J*A)(v:Slot n→ℂ):
    A*ᵥactualSpinAnti v=actualSpinAnti (A*ᵥv):=by
  change A*ᵥ((J:Op n)*ᵥstar v)=(J:Op n)*ᵥstar (A*ᵥv)
  rw [Matrix.mulVec_mulVec,actual_star_mulVec,Matrix.mulVec_mulVec,actual_quat_conj_commute A h]

def originalChiralKernel (M:Op n)(s:ℂ):Submodule ℂ (Slot n→ℂ):=
  LinearMap.ker M.mulVecLin ⊓ Module.End.eigenspace (chir:Op n).mulVecLin s

theorem originalChiralKernel_anti_stable (M:Op n)(s:ℂ)(hs:star s=s)
    (h:M.map (starRingEnd ℂ)*J=J*M):
    ∀v∈originalChiralKernel M s,actualSpinAnti v∈originalChiralKernel M s:=by
  intro v hv
  change (v∈LinearMap.ker M.mulVecLin) ∧ (v∈Module.End.eigenspace (chir:Op n).mulVecLin s) at hv
  rcases hv with ⟨hvM,hvχ⟩
  rw [LinearMap.mem_ker] at hvM
  rw [Module.End.mem_eigenspace_iff] at hvχ
  change M*ᵥv=0 at hvM
  change (chir:Op n)*ᵥv=s • v at hvχ
  change (actualSpinAnti v∈LinearMap.ker M.mulVecLin) ∧
    (actualSpinAnti v∈Module.End.eigenspace (chir:Op n).mulVecLin s)
  constructor
  · rw [LinearMap.mem_ker]
    change M*ᵥactualSpinAnti v=0
    rw [actualSpinAnti_commute M h,hvM,map_zero]
  · rw [Module.End.mem_eigenspace_iff]
    change (chir:Op n)*ᵥactualSpinAnti v=s • actualSpinAnti v
    have hrχ:(chir:Op n).map (starRingEnd ℂ)=chir:=chir_real
    have hχ:(chir:Op n).map (starRingEnd ℂ)*J=J*chir:=by rw [hrχ,chir_J_commute]
    rw [actualSpinAnti_commute chir hχ,hvχ,LinearMap.map_smulₛₗ]
    change star s • actualSpinAnti v=s • actualSpinAnti v
    rw [hs]

def actualSpinAntiOn (K:Submodule ℂ (Slot n→ℂ))(h:∀v∈K,actualSpinAnti v∈K):
    K→ₛₗ[starRingEnd ℂ]K:=actualSpinAnti.restrict h

theorem originalChiralKernel_even (M:Op n)(s:ℂ)(hs:star s=s)
    (h:M.map (starRingEnd ℂ)*J=J*M):
    Even (Module.finrank ℂ (originalChiralKernel M s)):=by
  let K:=originalChiralKernel M s
  let T:=actualSpinAntiOn K (originalChiralKernel_anti_stable M s hs h)
  apply even_finrank_of_anti_square T
  intro v
  apply Subtype.ext
  exact actualSpinAnti_sq (v:Slot n→ℂ)

theorem actual_A_majorana_quat (U:Config n)(β m:ℝ)(h:gaugeDensity β U≠0):
    (majoranaMatrix U m).map (starRingEnd ℂ)*J=J*majoranaMatrix U m:=by
  change (majoranaMatrix U m).map star*J=J*majoranaMatrix U m
  rw [actual_majorana_conj β U h m,J_transpose]
  simp only [neg_mul]
  rw [mul_assoc (J*majoranaMatrix U m) J J,J_square,mul_neg,mul_one,neg_neg]

theorem actual_A_massless_chiral_kernel_even (U:Config n)(β:ℝ)(s:ℂ)(hs:star s=s)(h:gaugeDensity β U≠0):
    Even (Module.finrank ℂ (originalChiralKernel (majoranaMatrix U 0) s)):=
  originalChiralKernel_even _ s hs (actual_A_majorana_quat U β 0 h)

theorem actual_P_massless_chiral_kernel_even (U:Config n)(β:ℝ)(s:ℂ)(hs:star s=s)(h:Magnetic.gaugeDensity β U≠0):
    Even (Module.finrank ℂ (originalChiralKernel (Magnetic.majorana U 0) s)):=
  originalChiralKernel_even _ s hs (quat_iff.mp (quat_majorana h 0))
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_massless_chiral_kernel_even
#print axioms B7ActualOldOriginalObsGauge.actual_P_massless_chiral_kernel_even
