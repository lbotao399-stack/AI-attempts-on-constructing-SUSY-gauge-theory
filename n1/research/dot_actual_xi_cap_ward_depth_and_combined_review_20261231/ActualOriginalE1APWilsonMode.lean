import ActualOriginalE1APModeShift
import XuGap.ActualU1WilsonFrameU01
import Mathlib.Tactic.Module

/-! Exact physical old all-four-AP Fourier reduction of the
Wilson numerator, on the original finite spin/color slots.
No independent AP sign at a liftSpin factor. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01
open scoped BigOperators Matrix Matrix.L2OpNorm
variable {n:ℕ}[NeZero n]

abbrev OldFiber := Fin 4×Fin 3

def actualOldAPModeLinear (q:Fin 4→ℂ):(OldFiber→ℂ)→ₗ[ℂ](Slot n→ℂ) where
  toFun:=actualOldAPMode q
  map_add' x y:=by ext i; simp [actualOldAPMode,mul_add]
  map_smul' c x:=by ext i; simp [actualOldAPMode,smul_eq_mul]; ring

theorem actualOldAPModeAdjointShift (hn:1<n)
    (q:Fin 4→ℂ)(hq:∀μ,q μ^n= -1)(v:OldFiber→ℂ)(μ:Fin 4):
    star (shift (1:Config n) μ)*ᵥactualOldAPMode q v=
      (q μ)⁻¹ • actualOldAPMode q v:=by
  have h0:q μ≠0:=by
    intro he
    have h:=hq μ
    rw [he,zero_pow (by omega : n≠0)] at h
    norm_num at h
  have he:=congrArg (fun w=>star (shift (1:Config n) μ)*ᵥw)
    (actualOldAPModeShift hn q hq v μ)
  rw [Matrix.mulVec_mulVec,actual_shift_unitaryL,Matrix.one_mulVec,
    Matrix.mulVec_smul] at he
  have h:=congrArg (fun w:(Slot n→ℂ)=>(q μ)⁻¹ • w) he
  simpa [smul_smul,h0] using h.symm

theorem actualOldAPModeLiftSpin (q:Fin 4→ℂ)(M:SpinM)(v:OldFiber→ℂ):
    liftSpin (n:=n) M*ᵥactualOldAPMode q v=
      actualOldAPMode q (fiberSpin M*ᵥv):=by
  funext i
  rcases i with ⟨x,a⟩
  rw [liftSpin_block,blockShift_mulVec]
  change (fiberSpin M *ᵥ
      (actualOldAPSitePhase q x • v)) a=
      actualOldAPSitePhase q x*(fiberSpin M*ᵥv) a
  rw [Matrix.mulVec_smul]
  rfl

theorem actualOldAPModeLap (hn:1<n)
    (q:Fin 4→ℂ)(hq:∀μ,q μ^n= -1)(v:OldFiber→ℂ)(μ:Fin 4):
    wilsonLap (1:Config n) μ*ᵥactualOldAPMode q v=
      (1-(1/2:ℂ)*(q μ+(q μ)⁻¹)) • actualOldAPMode q v:=by
  simp only [wilsonLap,Matrix.sub_mulVec,Matrix.one_mulVec,
    Matrix.smul_mulVec_assoc,Matrix.add_mulVec,actualOldAPModeShift hn q hq,
    actualOldAPModeAdjointShift hn q hq]
  module

theorem actualOldAPModeDiff (hn:1<n)
    (q:Fin 4→ℂ)(hq:∀μ,q μ^n= -1)(v:OldFiber→ℂ)(μ:Fin 4):
    wilsonDiff (1:Config n) μ*ᵥactualOldAPMode q v=
      ((1/2:ℂ)*(q μ-(q μ)⁻¹)) • actualOldAPMode q v:=by
  simp only [wilsonDiff,Matrix.smul_mulVec_assoc,Matrix.sub_mulVec,
    actualOldAPModeShift hn q hq,actualOldAPModeAdjointShift hn q hq]
  module

def actualOldAPWilsonFiber (q:Fin 4→ℂ):FiberM :=
  -1+∑μ:Fin 4,
    ((1-(1/2:ℂ)*(q μ+(q μ)⁻¹)) • (1:FiberM)+
      ((1/2:ℂ)*(q μ-(q μ)⁻¹)) • fiberSpin (gammaSpin μ))

theorem actualOldAPWilsonMode (hn:1<n)
    (q:Fin 4→ℂ)(hq:∀μ,q μ^n= -1)(v:OldFiber→ℂ):
    wilsonX (1:Config n)*ᵥactualOldAPMode q v=
      actualOldAPMode q (actualOldAPWilsonFiber q*ᵥv):=by
  let L:=actualOldAPModeLinear (n:=n) q
  change wilsonX (1:Config n)*ᵥ L v=L (actualOldAPWilsonFiber q*ᵥv)
  unfold wilsonX actualOldAPWilsonFiber
  simp only [Matrix.add_mulVec,Matrix.neg_mulVec,Matrix.one_mulVec,
    Matrix.sum_mulVec,map_add,map_neg,map_sum,Matrix.smul_mulVec_assoc,
    map_smul,Matrix.mulVec_mulVec]
  congr 1
  apply Finset.sum_congr rfl
  intro μ _
  change wilsonLap (1:Config n) μ*ᵥactualOldAPMode q v+
    (liftSpin (gammaSpin μ)*wilsonDiff (1:Config n) μ)*ᵥactualOldAPMode q v=_
  rw [←Matrix.mulVec_mulVec,actualOldAPModeLap hn q hq,
    actualOldAPModeDiff hn q hq,Matrix.mulVec_smul,actualOldAPModeLiftSpin]
  rfl

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldAPWilsonMode
