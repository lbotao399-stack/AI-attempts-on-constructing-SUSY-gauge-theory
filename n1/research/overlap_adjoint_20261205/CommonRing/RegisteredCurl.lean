import CommonRing.ThinAction
import CommonRing.ChargeOnLabels

/-! Curl (4) and Xu (4.4) order the two undotted terms oppositely.
Transfer the primitive, including the sign and original anomaly coefficient. -/
noncomputable section
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2700000
set_option maxRecDepth 5400

variable {H W Λ V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    [AddCommGroup V] [Module ℂ V] {A : CurlLine V} {F : ThinCurrent A}
    {G : ActualRNU18Registry J W Λ} {q bar : Fin 2 → Module.End ℂ W}
    (L : MatrixLabels G.sector) (b : RegistryWard G q bar)
    (T : ThinAction F q bar) (U : ThinShell F.density)
local notation "D" => actualCommonClassDeriv q bar

def ThinAction.seed := (1 / (2*F.cX) : ℂ) • T.send (U.unique.exists.choose • A.B)

theorem ThinAction.transported :
    bar 0 (T.send A.R) = bar 1 (T.send (U.unique.exists.choose • A.B)) := by
  have h := congrArg T.send U.unique.exists.choose_spec
  rw [T.right,T.right] at h
  exact smul_right_injective _ T.nonzero h

include L b in
theorem registered_curl :
    (-1/(2*F.cX):ℂ) •
      (D 1 0 (bar 0 (T.current 0 0)) - D 0 0 (bar 0 (T.current 1 0))) =
    bar 1 (T.seed U) := by
  have h := T.transported U
  rw [T.curl,map_sub,registered_commute L b,registered_commute L b] at h
  rw [ThinAction.seed,map_smul,← h,neg_div,neg_smul,← smul_neg,neg_sub]

#print axioms XuGap.NativeSchwartz.ThinAction.seed
#print axioms XuGap.NativeSchwartz.ThinAction.transported
#print axioms XuGap.NativeSchwartz.registered_curl
end XuGap.NativeSchwartz
