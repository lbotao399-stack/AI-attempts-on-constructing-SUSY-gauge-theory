import Step05ActualNativePriorCubicSlotSum432
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! A finite coordinate expansion of the actual old3 trilinear
bank; each coefficient is the same literal cross bank on three
numbered unit potentials. This proves differentiability without
an unbounded choice of multilinear extensions. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable (N:ℕ+)
local instance cubicPolyN:NeZero N.val:=⟨N.ne_zero⟩
local notation "V" => RawTopPhysicalPotential432 N.val
local notation "S" => Link N.val×Fin 3

def rawTopNativePriorCubicUnit432(q:S):V:=
  fun e c=>if (e,c)=q then 1 else 0

theorem rawTopNativePriorCubicCoordinateExpansion432(A:V):
    A=∑q:S,(A q.1 q.2)•rawTopNativePriorCubicUnit432 N q:=by
  classical
  funext e c
  rw [Finset.sum_apply,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,rawTopNativePriorCubicUnit432,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single (e,c)]
  · simp
  · intro q _ hq;simp [Ne.symm hq]
  · simp

theorem rawTopNativePriorCubicCrossSlotExpansion432(bank:RawTopDirectC3Bank432)
    (hAbs:∀f c,Summable (fun z:Fin 2→LiftVector=>|bank z f c|))
    (A:Fin 3→V)(i:Fin 3)(U:V):
    rawTopNativePriorCubicCross432 N bank (Function.update A i U)=
      ∑q:S,U q.1 q.2*rawTopNativePriorCubicCross432 N bank
        (Function.update A i (rawTopNativePriorCubicUnit432 N q)):=by
  have h:=congrArg (fun v:V=>rawTopNativePriorCubicCross432 N bank (Function.update A i v))
    (rawTopNativePriorCubicCoordinateExpansion432 N U)
  rw [rawTopNativePriorCubicCrossSumSlot432 N bank hAbs] at h
  simpa only [rawTopNativePriorCubicCrossScaleSlot432] using h

theorem rawTopNativePriorCubicCrossPolynomial432(bank:RawTopDirectC3Bank432)
    (hAbs:∀f c,Summable (fun z:Fin 2→LiftVector=>|bank z f c|))(A:Fin 3→V):
    rawTopNativePriorCubicCross432 N bank A=
      ∑q0:S,∑q1:S,∑q2:S,
        A 0 q0.1 q0.2*A 1 q1.1 q1.2*A 2 q2.1 q2.2*
        rawTopNativePriorCubicCross432 N bank
        (Function.update (Function.update (Function.update A 0 (rawTopNativePriorCubicUnit432 N q0))
          1 (rawTopNativePriorCubicUnit432 N q1)) 2 (rawTopNativePriorCubicUnit432 N q2)):=by
  classical
  have h0:=rawTopNativePriorCubicCrossSlotExpansion432 N bank hAbs A 0 (A 0)
  rw [Function.update_eq_self] at h0
  rw [h0]
  apply Finset.sum_congr rfl
  intro q0 _
  let A0:=Function.update A 0 (rawTopNativePriorCubicUnit432 N q0)
  have h1:=rawTopNativePriorCubicCrossSlotExpansion432 N bank hAbs A0 1 (A 1)
  have he1:Function.update A0 1 (A 1)=A0:=by
    have h:(A0 1)=A 1:=by simp [A0,Function.update,show (1:Fin 3)≠0 by decide]
    rw [←h,Function.update_eq_self]
  rw [he1] at h1
  change A 0 q0.1 q0.2*rawTopNativePriorCubicCross432 N bank A0=_
  rw [h1,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q1 _
  let A1:=Function.update A0 1 (rawTopNativePriorCubicUnit432 N q1)
  have h2:=rawTopNativePriorCubicCrossSlotExpansion432 N bank hAbs A1 2 (A 2)
  have he2:Function.update A1 2 (A 2)=A1:=by
    have h:(A1 2)=A 2:=by simp [A1,A0,Function.update,
      show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
    rw [←h,Function.update_eq_self]
  rw [he2] at h2
  change A 0 q0.1 q0.2*(A 1 q1.1 q1.2*rawTopNativePriorCubicCross432 N bank A1)=_
  rw [h2,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q2 _
  change _=A 0 q0.1 q0.2*A 1 q1.1 q1.2*A 2 q2.1 q2.2*
    rawTopNativePriorCubicCross432 N bank
      (Function.update A1 2 (rawTopNativePriorCubicUnit432 N q2))
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorCubicCrossPolynomial432
