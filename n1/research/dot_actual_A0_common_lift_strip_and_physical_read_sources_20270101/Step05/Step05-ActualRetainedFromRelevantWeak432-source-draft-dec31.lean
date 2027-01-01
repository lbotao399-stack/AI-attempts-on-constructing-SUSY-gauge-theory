import Step05ActualFirstOuterLiveSignedPrSmall432
import OriginalActualPhysicalRowsBuild851

/-! Actual original relaxed fine/coarse selector on an outer owner
row. Only true potentially relevant candidates need local small raw
chords. For any distant candidate with threshold≥2 the exact SU(2)
compact chord bound makes its predicate true without a local sector
condition. No selector differentiation. -/
namespace XuGap.ActualPhysicalRowsBuild851
open ActualNativeCurvatureChord851 ActualFiniteSU2OverlapU01
noncomputable section
variable {I:Type}[Fintype I]

theorem actualRetainedFromRelevantWeak432
    (t rsel:ℝ)(ht:0≤t)(hs:0<rsel)(d:I→I→ℝ)(r:I→ℝ)
    (p:I)(hd:∀q,0≤d p q)(hchord:∀q,r q≤2)
    (hWeak:∀q,t*Real.exp (d p q/rsel)<2→r q≤t):
    retained t rsel d r p=true:=by
  apply (retained_iff _ _ _ _ _).mpr
  intro q
  by_cases h:t*Real.exp (d p q/rsel)<2
  · exact (hWeak q h).trans (by
      have he:1≤Real.exp (d p q/rsel):=
        Real.one_le_exp_iff.mpr (div_nonneg (hd q) hs.le)
      simpa using mul_le_mul_of_nonneg_left he ht)
  · exact (hchord q).trans (le_of_not_gt h)

end
end XuGap.ActualPhysicalRowsBuild851
#print axioms XuGap.ActualPhysicalRowsBuild851.actualRetainedFromRelevantWeak432
