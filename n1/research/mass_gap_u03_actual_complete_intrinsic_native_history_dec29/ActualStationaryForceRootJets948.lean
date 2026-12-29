import XuGap.ActualStationaryRealBranchJets948
import XuGap.ActualStationaryForceHessianChain948

/-! Real-coordinate derivatives of the SAME holomorphic stationary
root. Actual force vanishing, actual derivative field and actual
fine/coarse Hessian decomposition determine first/second
coefficients through the true force inverse. -/
noncomputable section
namespace XuGap.ActualStationaryForceRootJets948
open Set Topology Filter
open XuGap.ActualStationaryRealBranchSmooth948 XuGap.ActualStationaryRealBranchJets948
open XuGap.ActualStationaryForceJets948 XuGap.ActualStationaryForceSecondChain948
open XuGap.ActualStationaryForceHessianChain948
variable {V E B F:Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem actual_root_coefficients (root:ℂ→V) (S:Set ℂ) (hs:IsOpen S)
    (hRoot:DifferentiableOn ℂ root S) (realSlice:V→L[ℝ]E)
    (r:ℝ) (hr:0<r) (hS:∀ t∈Ioo (-r) r,(t:ℂ)∈S)
    (force:B×E→F) (b:B) (J:ForceJets (E:=E) (B:=B) (F:=F))
    (A:(B×E)→((B×E)→L[ℝ]F)) (Hess:(B×E)→L[ℝ]((B×E)→L[ℝ]F))
    (hz:∀ t∈Ioo (-r) r,force (t•b,realBranch root realSlice t)=0)
    (hF:∀ t∈Ioo (-r) r,
      HasFDerivAt force (A (t•b,realBranch root realSlice t)) (t•b,realBranch root realSlice t))
    (hA:HasFDerivAt A Hess ((0:ℝ)•b,realBranch root realSlice 0))
    (hA0:∀ w z,A ((0:ℝ)•b,realBranch root realSlice 0) (w,z)=J.K z+J.coarse w)
    (hff:∀ v,Hess (0,v) (0,v)=(2:ℝ)•J.fineFine v v)
    (hfc:∀ v,Hess (0,v) (b,0)+Hess (b,0) (0,v)=(2:ℝ)•J.fineCoarse v b)
    (hcc:Hess (b,0) (b,0)=(2:ℝ)•J.coarseCoarse b b):
    let v:=realBranch root realSlice
    deriv v 0=first J b ∧ ((1/2:ℝ)•deriv (deriv v) 0)=second J b := by
  let v:=realBranch root realSlice
  let v1:=deriv v 0
  let v2:=(1/2:ℝ)•deriv (deriv v) 0
  obtain ⟨hv,hv2⟩:=actual_real_branch_jets root S hs hRoot realSlice r hr hS
  have h0:(0:ℝ)∈Ioo (-r) r:=⟨by linarith,hr⟩
  have hAd:=actual_hessian_along A Hess b v v1 hA (hv 0 h0)
  exact original_second force J b v (deriv v) (fun t=>A (t•b,v t)) r hr v1 v2 (Hess (b,v1))
    hF hv hz rfl hv2 hAd hA0 (hessian_diagonal J Hess b v1 (hff v1) (hfc v1) hcc)

end XuGap.ActualStationaryForceRootJets948
end

#print axioms XuGap.ActualStationaryForceRootJets948.actual_root_coefficients
