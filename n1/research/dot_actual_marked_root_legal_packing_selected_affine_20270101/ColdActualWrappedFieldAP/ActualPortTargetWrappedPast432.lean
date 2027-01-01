import ActualPortTargetRawSmearedPast432
import ActualPortTargetWrappedPastCore432
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
/-! Literal target TargetCutoffs.wrapped (even/odd total period
winds), in the same Euclidean coordinate convention. Strict
half-support survives periodization at the true centered reps.
No dropped AP odd-wind sign or changed target field normalization. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat Matrix
open scoped Classical BigOperators SchwartzMap
noncomputable section
set_option maxHeartbeats 900000

def actualPortTargetWrappedField432(d:ℝ)(l:ActualPortFieldLight432)
    (f:ActualPortSpace432→ℂ)(y:ActualPortSpace432):ℂ:=
  actualPortTargetWrapped432 d true f y+
    (if actualPortFieldOdd432 l then -1 else 1)*actualPortTargetWrapped432 d false f y

theorem actualPortTargetWrappedFieldPastSupport432(d:ℝ)(hd:0<d)(l:ActualPortFieldLight432)
    (f:ActualPortSpace432→ℂ)(hf:∀x,f x≠0→-d/2<x 3 ∧ x 3<0)
    (y:ActualPortSpace432)(hyL:-d/2≤y 3)(hyR:y 3≤d/2)
    (h:actualPortTargetWrappedField432 d l f y≠0): -d/2<y 3 ∧ y 3<0:=by
  by_contra hbad
  have h₀:actualPortTargetWrapped432 d true f y=0:=by
    by_contra hn
    exact hbad (actualPortTargetWrappedPastSupport432 d hd true f hf y hyL hyR hn)
  have h₁:actualPortTargetWrapped432 d false f y=0:=by
    by_contra hn
    exact hbad (actualPortTargetWrappedPastSupport432 d hd false f hf y hyL hyR hn)
  exact h (by simp [actualPortTargetWrappedField432,h₀,h₁])

theorem actualPortTargetWrappedCenteredSite432 {N:Side}(d:ℝ)(hd:0<d)(x:Site N):
    -d/2≤actualPortPositionPrefix432 (d/N.val) x 3 ∧
      actualPortPositionPrefix432 (d/N.val) x 3≤d/2:=by
  have hN:0<(N.val:ℝ):=by positivity
  have h:((x 3).valMinAbs:ℝ)*2∈Set.Ioc (-(N.val:ℝ)) (N.val:ℝ):=by
    constructor
    · exact_mod_cast (x 3).valMinAbs_mem_Ioc.1
    · exact_mod_cast (x 3).valMinAbs_mem_Ioc.2
  have hL:=mul_le_mul_of_nonneg_left h.1.le hd.le
  have hR:=mul_le_mul_of_nonneg_left h.2 hd.le
  change -d/2≤(d/N.val)*((x 3).valMinAbs:ℝ) ∧
    (d/N.val)*((x 3).valMinAbs:ℝ)≤d/2
  simp only [div_mul_eq_mul_div]
  constructor
  · apply (le_div_iff₀ hN).2
    nlinarith [hL]
  · apply (div_le_iff₀ hN).2
    nlinarith [hR]

end
end Paper
#print axioms Paper.actualPortTargetWrappedFieldPastSupport432

#print axioms Paper.actualPortTargetWrappedCenteredSite432
