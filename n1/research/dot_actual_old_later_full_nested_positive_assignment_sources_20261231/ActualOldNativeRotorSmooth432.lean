import ActualOldAdmittedRotorNeighborhood432
import XuGap.WardAxes
import Mathlib.Tactic.FunProp

/-! Literal original native actual LinkRotation rotor. The
same one stored positive link is varied, all others fixed.
Fundamental matrix entries are exactly finite sin/cos products,
not generic smooth-field assumptions. Native source only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open Filter
open scoped Matrix BigOperators Topology Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldRotorStoredLink432(U:Config n)(e l:Link n)(a:Fin 3)(τ:ℝ):
    ((colorRotation e a).flow.move τ U) l=
      if l=e then colorCurve a τ*U l else U l:=by
  by_cases h:l=e <;> simp [LinkRotation.flow,colorRotation,singleCurve,Pi.mul_apply,h]

theorem actualOldRotorFundamental432(U:Config n)(e l:Link n)(a:Fin 3)(τ:ℝ):
    fundamental (((colorRotation e a).flow.move τ U) l)=
      if l=e then rotor a τ*fundamental (U l) else fundamental (U l):=by
  rw [actualOldRotorStoredLink432]
  by_cases h:l=e <;> simp [h,fund_mul] <;> rfl

theorem actualOldRotorFundamental_smooth432(U:Config n)(e l:Link n)(a:Fin 3):
    ContDiff ℝ ⊤ (fun τ:ℝ=>fundamental (((colorRotation e a).flow.move τ U) l)):=by
  simp_rw [actualOldRotorFundamental432]
  by_cases h:l=e
  · simp only [h,if_true,rotor]
    fun_prop
  · simp only [h,if_false]
    exact contDiff_const

theorem actualOldRotorMoveContinuous432(U:Config n)(e:Link n)(a:Fin 3):
    Continuous (fun τ:ℝ=>(colorRotation e a).flow.move τ U):=by
  apply continuous_pi
  intro l
  simp_rw [actualOldRotorStoredLink432]
  by_cases h:l=e
  · simp only [h,if_true]
    apply Continuous.mul_const
    unfold colorCurve rotor
    fun_prop
  · simp only [h,if_false]
    exact continuous_const

theorem actualOldRotorMoveZero432(U:Config n)(e:Link n)(a:Fin 3):
    (colorRotation e a).flow.move 0 U=U:=LinkFlow.zero _ _

theorem actualOldAdmittedRotorNeighborhood_direct432(k:ℕ)
    (β:ℝ)(U:Config n)(e:Link n)(a:Fin 3)(hU:gaugeDensity β U≠0):
    ∀ᶠ τ in 𝓝 (0:ℝ),
      ‖slack (wilsonH ((colorRotation e a).flow.move τ U))‖≤1023/1024∧
      ∀x y:Site n,actualOldBlockHSsq
        (actualOldSiteBlock ((slack (wilsonH ((colorRotation e a).flow.move τ U)))^k) x y)
          ≤12*(1023/1024:ℝ)^(2*k):=
  actualOldAdmittedRotorNeighborhood432 k β U e a hU
    (actualOldRotorMoveContinuous432 U e a).continuousAt (actualOldRotorMoveZero432 U e a)

end
end XuGap.ActualMicroscopicRowsU01
