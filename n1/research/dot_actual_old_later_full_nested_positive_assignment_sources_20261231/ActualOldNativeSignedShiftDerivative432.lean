import ActualOldAdjointRotorDerivative432
import XuGap.ActualU1WilsonFrameU01
import XuGap.ActualU1BlockShiftU01

/-! Exact actual signed AP shift derivative at one physical
stored native rotor. FiberColor is real linear, the actual
site permutation is unchanged; derivative has only one
potential nonzero physical fiber block, norm≤2 globally.
No hard2 or independent backward variation. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
  XuGap.ActualU1BlockShiftU01
open scoped BigOperators Matrix Kronecker Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldFiberColorRealCLM432:ColorM→L[ℝ]FiberM:=
  LinearMap.toContinuousLinearMap {
    toFun:=fiberColor
    map_add' A B:=by ext i j; simp [fiberColor,Matrix.kronecker,Matrix.kroneckerMap,mul_add]
    map_smul' r A:=by ext i j; simp [fiberColor,Matrix.kronecker,Matrix.kroneckerMap]; ring
  }

def actualOldBlockShiftRealCLM432(μ:Fin 4):(Site n→FiberM)→L[ℝ]Op n:=
  LinearMap.toContinuousLinearMap {
    toFun:=blockShift (advancePerm μ)
    map_add' H K:=by ext i j; by_cases h:j.1=advancePerm μ i.1 <;> simp [blockShift,h]
    map_smul' r H:=by ext i j; by_cases h:j.1=advancePerm μ i.1 <;> simp [blockShift,h]
  }

def actualOldRotorShiftFiberVelocity432(U:Config n)(e:Link n)(μ:Fin 4)
    (c:Fin 3)(τ:ℝ)(x:Site n):FiberM:=
  if (x,μ)=e then
    spinSeam x μ • fiberColor (actualOldAdjointGenerator432 c*adMatrix (colorCurve c τ*U e))
  else 0

/-- Physical derivative at a true native stored positive link
e and color c, on the actual signed shift of direction μ. -/
def actualOldRotorShiftVelocity432(U:Config n)(e:Link n)(c:Fin 3)(μ:Fin 4)(τ:ℝ):Op n:=
  blockShift (advancePerm μ)
    (actualOldRotorShiftFiberVelocity432 U e μ c τ)

theorem actualOldRotorShiftFiber_hasDerivAt432
    (U:Config n)(e:Link n)(c:Fin 3)(μ:Fin 4)(τ:ℝ)(x:Site n):
    HasDerivAt (fun t:ℝ=>shiftFiber ((colorRotation e c).flow.move t U) μ x)
      (actualOldRotorShiftFiberVelocity432 U e μ c τ x) τ:=by
  by_cases h:(x,μ)=e
  · have he:∀t:ℝ,shiftFiber ((colorRotation e c).flow.move t U) μ x=
        spinSeam x μ • fiberColor (adMatrix (colorCurve c t*U e)):=by
      intro t
      simp [shiftFiber,actualOldRotorStoredLink432,h]
    simp_rw [he,actualOldRotorShiftFiberVelocity432,if_pos h]
    exact (actualOldFiberColorRealCLM432.hasFDerivAt.comp_hasDerivAt τ
      (actualOldAdjointRotor_deriv432 (U e) c τ).1).const_smul (spinSeam x μ)
  · have he:∀t:ℝ,shiftFiber ((colorRotation e c).flow.move t U) μ x=shiftFiber U μ x:=by
      intro t
      simp [shiftFiber,actualOldRotorStoredLink432,h]
    simp_rw [he,actualOldRotorShiftFiberVelocity432,if_neg h]
    exact hasDerivAt_const _ _

theorem actualOldRotorShift_hasDerivAt432(U:Config n)(e:Link n)(c:Fin 3)(μ:Fin 4)(τ:ℝ):
    HasDerivAt (fun t:ℝ=>shift ((colorRotation e c).flow.move t U) μ)
      (actualOldRotorShiftVelocity432 U e c μ τ) τ:=by
  have hf:HasDerivAt
      (fun t:ℝ=>shiftFiber ((colorRotation e c).flow.move t U) μ)
      (actualOldRotorShiftFiberVelocity432 U e μ c τ) τ:=
    hasDerivAt_pi.mpr (fun x=>actualOldRotorShiftFiber_hasDerivAt432 U e c μ τ x)
  simp_rw [shift_block]
  exact (actualOldBlockShiftRealCLM432 (n:=n) μ).hasFDerivAt.comp_hasDerivAt τ hf

theorem actualOldRotorShiftVelocity_other432(U:Config n)(e:Link n)(c:Fin 3)(μ:Fin 4)(τ:ℝ)
    (h:μ≠e.2):actualOldRotorShiftVelocity432 U e c μ τ=0:=by
  unfold actualOldRotorShiftVelocity432
  ext i j
  have he:(i.1,μ)≠e:=fun h0=>h (congrArg Prod.snd h0)
  simp [blockShift,actualOldRotorShiftFiberVelocity432,he]

theorem actualOldRotorShiftVelocity_norm432(U:Config n)(e:Link n)(c:Fin 3)(μ:Fin 4)(τ:ℝ):
    ‖actualOldRotorShiftVelocity432 U e c μ τ‖≤2:=by
  unfold actualOldRotorShiftVelocity432
  apply blockShift_norm_le _ _ _ (by norm_num)
  intro x
  by_cases h:(x,μ)=e
  · simp only [actualOldRotorShiftFiberVelocity432,if_pos h,norm_smul]
    have hs:‖spinSeam x μ‖=1:=by unfold spinSeam;split <;> norm_num
    rw [hs,one_mul]
    exact (fiberColor_norm_le _).trans (actualOldAdjointRotor_deriv432 (U e) c τ).2
  · simp [actualOldRotorShiftFiberVelocity432,h]

end
end XuGap.ActualMicroscopicRowsU01
