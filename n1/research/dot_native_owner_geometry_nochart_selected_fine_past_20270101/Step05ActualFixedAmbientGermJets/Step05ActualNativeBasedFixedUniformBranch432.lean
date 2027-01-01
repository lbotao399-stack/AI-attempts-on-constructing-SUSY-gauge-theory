import Step05ActualNativeBasedFlatStationary432
import Step05ActualNativeBasedBranchUniformJet432
import ActualOldNativeJointBasedFrameIFT432

/-! Single actual flat bank branch chosen before all native periods.
Use the genuine fixed flat completed Y/Jacobian and same actual pair
bank, not a period-dependent minimizer selector. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "F" => ActualOldBasedMatrixBank432 I
local notation "Z" => FrameVec I

theorem rawTopNativeActualBasedFixedUniformBranch432:
    ∃ψ:F→Z,ψ actualOldBasedFlatBank432=0∧ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432∧
      (∀ᶠ p in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:Z)),
        actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2)∧
      ∃C D:ℝ,0≤C∧1≤D∧∀(n:ℕ)[NeZero n],∀r:Site n,∀lift:I→LiftVector,∀σ:FrameOrder,∀P:ℕ,
      (∀i j,|lift i j|≤(P:ℤ))→∀k:ℕ,k ≤ 4 → 
      ‖iteratedFDeriv ℝ k (ψ∘rawTopNativeActualBasedBank432 r lift σ) 0‖≤
        k.factorial*C*(D*(16*P:ℝ))^k:=by
  have hY:=rawTopNativeBasedFlatStationary432 (I:=I)
  have hH:IsUnit (actualOldBasedJacobian432 (actualOldBasedFlatBank432 (I:=I)) 0).det:=by
    apply actualOldFrameH0CloseIsUnit432
    rw [actualOldBasedFlatJacobianEqH0432,sub_self,norm_zero];norm_num
  obtain ⟨ψ,h0,hψ,_,hU⟩:=actualOldNativeJointBasedFrameIFT432 _ _ hY hH
  exact ⟨ψ,h0,hψ,hU,rawTopNativeActualBasedBranchUniformJet432 ψ hψ⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualBasedFixedUniformBranch432
