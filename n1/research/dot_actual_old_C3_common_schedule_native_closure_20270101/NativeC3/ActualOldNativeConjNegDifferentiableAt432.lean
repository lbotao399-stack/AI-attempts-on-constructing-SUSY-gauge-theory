import ActualHistoryLocalBoxIdentity432
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.RealDeriv

/-! The negative-conjugate physical momentum involution is
real-linear. Conjugating both source and output restores complex
linearity, so reflection of a holomorphic entry is complex
differentiable. No illicit complex differentiation of star alone. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualOldNativeMomentumConjNegCLM432:HistMomentum→L[ℝ] HistMomentum:=
  ContinuousLinearMap.pi (fun i:Fin 4=>
    -(Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)))

theorem actualOldNativeMomentumConjNegApply432(p:HistMomentum):
    actualOldNativeMomentumConjNegCLM432 p=(fun i=>-star (p i)):=by
  funext i
  rfl

def actualOldNativeReflectedDeriv432(D:HistMomentum→L[ℂ] ℂ):HistMomentum→L[ℂ] ℂ:=
  let R:=Complex.conjCLE.toContinuousLinearMap.comp
    ((D.restrictScalars ℝ).comp actualOldNativeMomentumConjNegCLM432)
  { toLinearMap:=
      { toFun:=R
        map_add':=R.map_add
        map_smul':=by
          intro a p
          have h:actualOldNativeMomentumConjNegCLM432 (a • p)=star a • actualOldNativeMomentumConjNegCLM432 p:=by
            rw [actualOldNativeMomentumConjNegApply432,actualOldNativeMomentumConjNegApply432]
            funext i
            simp [Pi.smul_apply,smul_eq_mul,star_mul,mul_comm]
          change star (D (actualOldNativeMomentumConjNegCLM432 (a • p)))=
            a • star (D (actualOldNativeMomentumConjNegCLM432 p))
          rw [h,D.map_smul]
          simp [smul_eq_mul,star_mul,mul_comm] }
    cont:=R.continuous }

theorem actualOldNativeReflectedDerivRestrict432(D:HistMomentum→L[ℂ] ℂ):
    (actualOldNativeReflectedDeriv432 D).restrictScalars ℝ=
      Complex.conjCLE.toContinuousLinearMap.comp
        ((D.restrictScalars ℝ).comp actualOldNativeMomentumConjNegCLM432):=by
  ext p
  rfl

theorem actualOldNativeConjNegDifferentiableAt432(f:HistMomentum→ℂ)(p:HistMomentum)
    (hf:DifferentiableAt ℂ f (fun i=>-star (p i))):
    DifferentiableAt ℂ (fun q=>star (f (fun i=>-star (q i)))) p:=by
  let R:=actualOldNativeMomentumConjNegCLM432
  let D:=fderiv ℂ f (R p)
  have hd:HasFDerivAt f D (R p):=by
    dsimp [D,R]
    rw [actualOldNativeMomentumConjNegApply432]
    exact hf.hasFDerivAt
  have hR:=R.hasFDerivAt (x:=p)
  have hC:=Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x:=f (R p))
  have hreal:=hC.comp p ((hd.restrictScalars ℝ).comp p hR)
  have hc:=hasFDerivAt_of_restrictScalars ℝ hreal (actualOldNativeReflectedDerivRestrict432 D)
  have hEq:(fun q=>Complex.conjCLE.toContinuousLinearMap (f (R q)))=
      (fun q=>star (f (fun i=>-star (q i)))):=by
    funext q
    change star (f (R q))=star (f (fun i=>-star (q i)))
    rw [show R q=(fun i=>-star (q i)) from actualOldNativeMomentumConjNegApply432 q]
  have hDiff: DifferentiableAt ℂ (fun q=>Complex.conjCLE.toContinuousLinearMap (f (R q))) p:=hc.differentiableAt
  rw [hEq] at hDiff
  exact hDiff

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeConjNegDifferentiableAt432
