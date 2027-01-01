import Step05ActualOriginalMultivariateFrameIFT432
import Step05ActualOriginalProtectedMeanSmoothCore432
import ActualOldProtectedNormalizedMeanNonzero432
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Exact protected connector smoothness after original
multivariate frame IFT. The finite ordered route/J-fold mean is
literal; its physical positive normalization radius is derived
from actual nonzero matrix mean, not independently supplied.
Actual selected-frame agreement remains a separate hypothesis. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option autoImplicit false
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "A"=>ActualFrameInput n
local notation "Z"=>FrameVec I

/-- The true original normalized mean matrix is smooth at all
nonzero physical means, through the actual Frobenius radius. -/
theorem rawTopActualNormalizedMeanEntrySmooth432(Q:A→Mat2)(hQ:∀i j,ContDiffAt ℝ ⊤ (fun a=>Q a i j) 0)
    (hn:Q 0≠0)(i j:Fin 2):
    ContDiffAt ℝ ⊤ (fun a=>actualFirstProtectedNormalizedMean432 (Q a) i j) 0:=by
  let R:=fun a:A=>(Matrix.trace (star (Q a)*Q a)).re/2
  have hR0:0<R 0:=actualOldPhysicalMeanRadiusPositive432 (Q 0) hn
  have hform: R=(fun a:A=>(∑u:Fin 2,∑v:Fin 2,
      ((Q a v u).re^2+(Q a v u).im^2))/2):=by
    funext a
    simp [R,Matrix.trace,Matrix.mul_apply,Matrix.star_apply,Complex.mul_re,pow_two]
  have hR:ContDiffAt ℝ ⊤ R 0:=by
    rw [hform]
    apply ContDiffAt.div_const
    apply ContDiffAt.sum
    intro u _
    apply ContDiffAt.sum
    intro v _
    exact ((Complex.reCLM.contDiff.contDiffAt.comp _ (hQ v u)).pow 2).add
      ((Complex.imCLM.contDiff.contDiffAt.comp _ (hQ v u)).pow 2)
  have hS:ContDiffAt ℝ ⊤ (fun a:A=>Real.sqrt (R a)) 0:=hR.sqrt hR0.ne'
  have hCast:ContDiffAt ℝ ⊤ (fun a:A=>((Real.sqrt (R a):ℝ):ℂ)) 0:=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ hS
  have hNz:((Real.sqrt (R 0):ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hR0).ne'
  have hInv:ContDiffAt ℝ ⊤ (fun a:A=>((Real.sqrt (R a):ℝ):ℂ)⁻¹) 0:=hCast.inv hNz
  change ContDiffAt ℝ ⊤ (fun a=>((Real.sqrt (R a):ℝ):ℂ)⁻¹*Q a i j) 0
  exact hInv.mul (hQ i j)

variable {L J:ℕ}

set_option maxHeartbeats 1000000 in
theorem rawTopActualProtectedConnectorWithFramesSmooth432(U:Config n)
    (rL rR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)(r0:I)(axis:Fin 4)
    (member:ActualFirstVariableOffsetChoice L J→I)(ψL ψR:A→Z)
    (hL:ContDiffAt ℝ ⊤ ψL 0)(hR:ContDiffAt ℝ ⊤ ψR 0)(i j:Fin 2):
    ContDiffAt ℝ ⊤ (fun a=>actualFirstProtectedConnectorMean432 U rL rR lift σL σR
      a (ψL a) (ψR a) r0 L J axis member i j) 0:=by
  have hInner:ContDiffAt ℝ ⊤ (fun a:A=>(a,(ψL a,ψR a))) 0:=
    contDiffAt_id.prodMk (hL.prodMk hR)
  change ContDiffAt ℝ ⊤ ((fun az:A×(Z×Z)=>actualFirstProtectedConnectorMean432 U rL rR lift σL σR az.1 az.2.1 az.2.2 r0 L J axis member i j) ∘ (fun a:A=>(a,(ψL a,ψR a)))) 0
  exact (actualOldProtectedConnectorMeanEntrySmooth432 U rL rR lift σL σR r0 axis member i j).contDiffAt.comp _ hInner

theorem rawTopActualProtectedNormalizedWithFramesSmooth432(U:Config n)
    (rL rR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)(r0:I)(axis:Fin 4)
    (member:ActualFirstVariableOffsetChoice L J→I)(ψL ψR:A→Z)
    (hL:ContDiffAt ℝ ⊤ ψL 0)(hR:ContDiffAt ℝ ⊤ ψR 0)
    (hn:actualFirstProtectedConnectorMean432 U rL rR lift σL σR 0
      (ψL 0) (ψR 0) r0 L J axis member≠0)(i j:Fin 2):
    ContDiffAt ℝ ⊤ (fun a=>actualFirstProtectedNormalizedMean432
      (actualFirstProtectedConnectorMean432 U rL rR lift σL σR a (ψL a) (ψR a) r0 L J axis member) i j) 0:=
  rawTopActualNormalizedMeanEntrySmooth432 _
    (rawTopActualProtectedConnectorWithFramesSmooth432 U rL rR lift σL σR r0 axis member ψL ψR hL hR) hn i j

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.rawTopActualNormalizedMeanEntrySmooth432
#print axioms Step17Source.Occupied.HardTwo.rawTopActualProtectedConnectorWithFramesSmooth432
#print axioms Step17Source.Occupied.HardTwo.rawTopActualProtectedNormalizedWithFramesSmooth432
