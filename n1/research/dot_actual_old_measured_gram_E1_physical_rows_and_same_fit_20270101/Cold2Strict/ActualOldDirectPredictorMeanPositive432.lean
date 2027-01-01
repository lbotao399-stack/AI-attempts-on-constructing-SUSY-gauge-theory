import ActualOldDirectProtectedGermDerivative432
import ActualOldDirectReferenceDQCore432

/-! Literal actual protected group predictor nonzero matrix
implies strictly positive physical pre-normalization radius.
No input-strike dependent new hUnit. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section

theorem actualOldDirectMeanRadiusNonnegative432(F:ℝ→Mat2)(t:ℝ):
    0≤actualOldDirectMeanRadius432 F t:=by
  have he:actualOldDirectMeanRadius432 F t=
      (∑i:Fin 2,∑j:Fin 2,((F t j i).re^2+(F t j i).im^2))/2:=by
    simp [actualOldDirectMeanRadius432,Matrix.trace,Matrix.mul_apply,Matrix.star_apply,Complex.mul_re,pow_two]
  rw [he]
  positivity

theorem actualOldDirectMeanRadiusPosOfNormalizedNonzero432(F:ℝ→Mat2)(t:ℝ)
    (hn:actualFirstProtectedNormalizedMean432 (F t)≠0):
    0<actualOldDirectMeanRadius432 F t:=by
  have hh:=actualOldDirectMeanRadiusNonnegative432 F t
  by_contra! h
  have he:actualOldDirectMeanRadius432 F t=0:=le_antisymm h hh
  apply hn
  unfold actualFirstProtectedNormalizedMean432
  change ((Real.sqrt (actualOldDirectMeanRadius432 F t):ℝ):ℂ)⁻¹ • F t=0
  rw [he,Real.sqrt_zero,Complex.ofReal_zero,inv_zero,zero_smul]

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

theorem actualOldDirectProtectedMeanPositive432(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:ActualFrameInput N.val)
    (hn:actualOldDirectReferencePredictorMatrix432 N U D≠0):
    0<actualOldDirectMeanRadius432 (actualOldDirectUnnormalizedGerm432 N U D A) 0:=by
  apply actualOldDirectMeanRadiusPosOfNormalizedNonzero432
  simpa [actualOldDirectUnnormalizedGerm432,actualOldDirectReferencePredictorMatrix432] using hn
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDirectProtectedMeanPositive432
