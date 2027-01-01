import ActualOldProtectedRootEntrySmooth432
import ActualOldDirectReferenceDQCore432
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual literal direct old normalized connector germ has a
matrix derivative under its true positive mean radius. No hDeriv
oracle; fixed U and same true physical ordered frame velocities. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

def actualOldDirectUnnormalizedGerm432(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:ActualFrameInput N.val)(t:ℝ):Mat2:=
  let vL:=actualFirstReferenceFrameVelocity432 N U (actualOrderedFrameTable D.rootL D.lift D.σL) D.zL A
  let vR:=actualFirstReferenceFrameVelocity432 N U (actualOrderedFrameTable D.rootR D.lift D.σR) D.zR A
  actualFirstProtectedConnectorMean432 U D.rootL D.rootR D.lift D.σL D.σR
        (t • A) (D.zL+t • vL) (D.zR+t • vR) D.r0 L J D.axis D.member

set_option maxHeartbeats 1000000 in
theorem actualOldDirectUnnormalizedEntrySmooth432(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:ActualFrameInput N.val)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun t:ℝ=>actualOldDirectUnnormalizedGerm432 N U D A t i j):=by
  let vL:=actualFirstReferenceFrameVelocity432 N U (actualOrderedFrameTable D.rootL D.lift D.σL) D.zL A
  let vR:=actualFirstReferenceFrameVelocity432 N U (actualOrderedFrameTable D.rootR D.lift D.σR) D.zR A
  let PL:=fun t:ℝ=>(t • A,D.zL+t • vL)
  let PR:=fun t:ℝ=>(t • A,D.zR+t • vR)
  have hL:ContDiff ℝ ⊤ PL:=by fun_prop
  have hR:ContDiff ℝ ⊤ PR:=by fun_prop
  unfold actualOldDirectUnnormalizedGerm432
  unfold actualFirstProtectedConnectorMean432
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro d _
  let X:=fun t:ℝ=>actualFirstProtectedRootFrameMatrix432 U D.rootL D.lift D.σL (t • A) (D.zL+t • vL) D.r0 (D.member d)
  let P:=fun t:ℝ=>actualFramePathMatrix U (t • A)
    (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d))) (List.replicate L (.inl D.axis))
  let Y:=fun t:ℝ=>actualFirstProtectedRootFrameInverse432 U D.rootR D.lift D.σR (t • A) (D.zR+t • vR) D.r0 (D.member d)
  have hX:∀i j,ContDiff ℝ ⊤ (fun t:ℝ=>X t i j):=by
    intro i j
    have h:=actualOldProtectedRootFrameEntrySmooth432 U D.rootL D.lift D.σL D.r0 (D.member d) i j
    change ContDiff ℝ ⊤ ((fun az:ActualFrameInput N.val×FrameVec I=>actualFirstProtectedRootFrameMatrix432 U D.rootL D.lift D.σL az.1 az.2 D.r0 (D.member d) i j) ∘ PL)
    exact h.comp hL
  have hP:∀i j,ContDiff ℝ ⊤ (fun t:ℝ=>P t i j):=by
    intro i j
    have h:=actualOldFramePathEntrySmooth432 (I:=I) U
      (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d))) (List.replicate L (.inl D.axis)) i j
    change ContDiff ℝ ⊤ ((fun az:ActualFrameInput N.val×FrameVec I=>actualFramePathMatrix U az.1 (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d))) (List.replicate L (.inl D.axis)) i j) ∘ PL)
    exact h.comp hL
  have hY:∀i j,ContDiff ℝ ⊤ (fun t:ℝ=>Y t i j):=by
    intro i j
    have h:=actualOldProtectedRootInverseEntrySmooth432 U D.rootR D.lift D.σR D.r0 (D.member d) i j
    change ContDiff ℝ ⊤ ((fun az:ActualFrameInput N.val×FrameVec I=>actualFirstProtectedRootFrameInverse432 U D.rootR D.lift D.σR az.1 az.2 D.r0 (D.member d) i j) ∘ PR)
    exact h.comp hR
  exact actualOldMatrixEntryProductSmooth432 (fun t=>X t*P t) Y
    (actualOldMatrixEntryProductSmooth432 X P hX hP) hY i j

def actualOldDirectMeanRadius432(F:ℝ→Mat2)(t:ℝ):ℝ:=
  (Matrix.trace (star (F t)*F t)).re/2

theorem actualOldDirectMeanRadiusSmooth432(F:ℝ→Mat2)
    (h:∀i j,ContDiff ℝ ⊤ (fun t=>F t i j)):
    ContDiff ℝ ⊤ (actualOldDirectMeanRadius432 F):=by
  have he:actualOldDirectMeanRadius432 F=
      (fun t=>(∑i:Fin 2,∑j:Fin 2,((F t j i).re^2+(F t j i).im^2))/2):=by
    funext t
    simp [actualOldDirectMeanRadius432,Matrix.trace,Matrix.mul_apply,Matrix.star_apply,Complex.mul_re,pow_two]
  rw [he]
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact ((Complex.reCLM.contDiff.comp (h j i)).pow 2).add ((Complex.imCLM.contDiff.comp (h j i)).pow 2)

theorem actualOldNormalizedProtectedEntryDifferentiable432(F:ℝ→Mat2)
    (h:∀i j,ContDiff ℝ ⊤ (fun t=>F t i j))
    (hr:0<actualOldDirectMeanRadius432 F 0)(i j:Fin 2):
    DifferentiableAt ℝ (fun t=>actualFirstProtectedNormalizedMean432 (F t) i j) 0:=by
  have hh:=((actualOldDirectMeanRadiusSmooth432 F h).differentiable (by simp) 0).hasDerivAt
  have hs:=hh.sqrt hr.ne'
  have hc:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hs
  have hc' : HasDerivAt (fun t:ℝ=>(Real.sqrt (actualOldDirectMeanRadius432 F t):ℂ)) _ 0 := hc
  have hi:=hc'.inv (by exact_mod_cast (Real.sqrt_pos.2 hr).ne')
  have hm:=hi.mul (((h i j).differentiable (by simp) 0).hasDerivAt)
  have he: ((fun t:ℝ=>(Real.sqrt (actualOldDirectMeanRadius432 F t):ℂ))⁻¹ * fun t=>F t i j)=
    (fun t=>actualFirstProtectedNormalizedMean432 (F t) i j):=rfl
  rw [he] at hm
  exact hm.differentiableAt

set_option maxHeartbeats 1000000 in
theorem actualOldDirectProtectedGermDerivative432(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:ActualFrameInput N.val)
    (hr:0<actualOldDirectMeanRadius432 (actualOldDirectUnnormalizedGerm432 N U D A) 0):
    ∃d:Mat2,HasDerivAt (actualOldDirectProtectedGerm432 N U D A) d 0:=by
  let F:=actualOldDirectUnnormalizedGerm432 N U D A
  let Q:=actualOldDirectProtectedGerm432 N U D A
  let d:Mat2:=fun i j=>deriv (fun t=>Q t i j) 0
  refine ⟨d,?_⟩
  rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS]
  apply Asymptotics.isLittleOTVS_pi.mpr
  intro i
  apply Asymptotics.isLittleOTVS_pi.mpr
  intro j
  have h: DifferentiableAt ℝ (fun t=>Q t i j) 0:=
    actualOldNormalizedProtectedEntryDifferentiable432 F
      (actualOldDirectUnnormalizedEntrySmooth432 N U D A) hr i j
  have hd:=h.hasDerivAt.hasFDerivAt.isLittleOTVS
  simpa [d,ContinuousLinearMap.toSpanSingleton_apply,Matrix.smul_apply] using hd

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDirectProtectedGermDerivative432
