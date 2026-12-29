import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv

/-! The actual stationary root obtained by holomorphic contraction
on its true complex line gives C² real-coordinate branch on the same
open real interval, with the fixed original real-coordinate map. -/
noncomputable section
namespace XuGap.ActualStationaryRealBranchSmooth948
open Set Topology
variable {V E:Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_real_branch_C2 (root:ℂ→V) (S:Set ℂ) (hs:IsOpen S)
    (hr:DifferentiableOn ℂ root S) (realSlice:V→L[ℝ]E) (x:ℝ) (hx:(x:ℂ)∈S):
    ContDiffAt ℝ 2 (fun t:ℝ=>realSlice (root (t:ℂ))) x := by
  have hA:=hr.analyticAt (hs.mem_nhds hx)
  have hB : ContDiffAt ℂ 2 root (x:ℂ) := hA.contDiffAt
  have hC : ContDiffAt ℝ 2 root (x:ℂ) := hB.restrict_scalars ℝ
  have hR : ContDiffAt ℝ 2 ((↑):ℝ→ℂ) x:=Complex.ofRealCLM.contDiff.contDiffAt
  exact realSlice.contDiff.contDiffAt.comp x (hC.comp x hR)

end XuGap.ActualStationaryRealBranchSmooth948
end

#print axioms XuGap.ActualStationaryRealBranchSmooth948.actual_real_branch_C2
