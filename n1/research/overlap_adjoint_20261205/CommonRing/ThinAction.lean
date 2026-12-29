import CommonRing.ThinCurrent
import XuGap.ActualCommonClassDerivative

/-! Send common classes to one physical representation. The factor on both
odd actions must square to the prescribed derivative conversion. -/
noncomputable section
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2000000

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {A : CurlLine V} (F : ThinCurrent A) (q bar : Fin 2 → Module.End ℂ W)

structure ThinAction where
  send : V →ₗ[ℂ] W
  r : ℂ
  factor : r*r = F.c * ((1/2:ℂ) * (descentPhase * descentPhase))
  left : ∀ i x, send (F.Q i x) = r • q i (send x)
  right : ∀ i x, send (A.bar i x) = r • bar i (send x)

variable {F q bar} (T : ThinAction F q bar)

def ThinAction.current (i j : Fin 2) := T.send (F.J i j)

theorem ThinAction.nonzero : T.r ≠ 0 := by
  have h : descentPhase ≠ 0 := Complex.exp_ne_zero _
  have k := T.factor
  intro e
  rw [e,mul_zero] at k
  exact mul_ne_zero F.hc (mul_ne_zero (by norm_num) (mul_ne_zero h h)) k.symm

theorem ThinAction.chiral (i : Fin 2) : bar i (T.send F.φ) = 0 := by
  have h := T.right i F.φ
  rw [F.chiral,map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left T.nonzero

theorem ThinAction.trace (i : Fin 2) :
    bar 1 (T.current i 0) - bar 0 (T.current i 1) = F.cX • q i (T.send F.φ) := by
  have h := congrArg T.send (F.trace i)
  rw [map_sub,map_smul,T.left,T.right,T.right,← smul_sub,smul_comm F.cX] at h
  exact smul_right_injective _ T.nonzero h

theorem ThinAction.derivative (i j : Fin 2) (x : V) :
    T.send (thinDerivative A F.Q F.c i j x) = actualCommonClassDeriv q bar i j (T.send x) := by
  simp only [thinDerivative,actualCommonClassDeriv,LinearMap.smul_apply,LinearMap.add_apply,
    Module.End.mul_apply,map_smul,map_add,T.left,T.right,← smul_add]
  rw [smul_smul T.r,T.factor,smul_smul,inv_mul_cancel_left₀ F.hc]

theorem ThinAction.curl :
    T.send A.R = actualCommonClassDeriv q bar 0 0 (T.current 1 0) -
      actualCommonClassDeriv q bar 1 0 (T.current 0 0) := by
  rw [F.curl,map_sub,T.derivative,T.derivative]
  rfl

#print axioms XuGap.NativeSchwartz.ThinAction
#print axioms XuGap.NativeSchwartz.ThinAction.current
#print axioms XuGap.NativeSchwartz.ThinAction.nonzero
#print axioms XuGap.NativeSchwartz.ThinAction.chiral
#print axioms XuGap.NativeSchwartz.ThinAction.trace
#print axioms XuGap.NativeSchwartz.ThinAction.derivative
#print axioms XuGap.NativeSchwartz.ThinAction.curl
end XuGap.NativeSchwartz
