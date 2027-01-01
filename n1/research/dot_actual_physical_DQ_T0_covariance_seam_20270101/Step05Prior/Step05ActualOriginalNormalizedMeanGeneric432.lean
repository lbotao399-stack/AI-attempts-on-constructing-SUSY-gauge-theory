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
variable {A:Type}[NormedAddCommGroup A][NormedSpace ℝ A]

/-- The true original normalized mean matrix is smooth at all
nonzero physical means, through the actual Frobenius radius. -/
theorem rawTopActualNormalizedMeanAtEntrySmooth432(x:A)(Q:A→Mat2)(hQ:∀i j,ContDiffAt ℝ ⊤ (fun a=>Q a i j) x)
    (hn:Q x≠0)(i j:Fin 2):
    ContDiffAt ℝ ⊤ (fun a=>actualFirstProtectedNormalizedMean432 (Q a) i j) x:=by
  let R:=fun a:A=>(Matrix.trace (star (Q a)*Q a)).re/2
  have hR0:0<R x:=actualOldPhysicalMeanRadiusPositive432 (Q x) hn
  have hform: R=(fun a:A=>(∑u:Fin 2,∑v:Fin 2,
      ((Q a v u).re^2+(Q a v u).im^2))/2):=by
    funext a
    simp [R,Matrix.trace,Matrix.mul_apply,Matrix.star_apply,Complex.mul_re,pow_two]
  have hR:ContDiffAt ℝ ⊤ R x:=by
    rw [hform]
    apply ContDiffAt.div_const
    apply ContDiffAt.sum
    intro u _
    apply ContDiffAt.sum
    intro v _
    exact ((Complex.reCLM.contDiff.contDiffAt.comp _ (hQ v u)).pow 2).add
      ((Complex.imCLM.contDiff.contDiffAt.comp _ (hQ v u)).pow 2)
  have hS:ContDiffAt ℝ ⊤ (fun a:A=>Real.sqrt (R a)) x:=hR.sqrt hR0.ne'
  have hCast:ContDiffAt ℝ ⊤ (fun a:A=>((Real.sqrt (R a):ℝ):ℂ)) x:=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ hS
  have hNz:((Real.sqrt (R x):ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hR0).ne'
  have hInv:ContDiffAt ℝ ⊤ (fun a:A=>((Real.sqrt (R a):ℝ):ℂ)⁻¹) x:=hCast.inv hNz
  change ContDiffAt ℝ ⊤ (fun a=>((Real.sqrt (R a):ℝ):ℂ)⁻¹*Q a i j) x
  exact hInv.mul (hQ i j)


end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.rawTopActualNormalizedMeanAtEntrySmooth432
