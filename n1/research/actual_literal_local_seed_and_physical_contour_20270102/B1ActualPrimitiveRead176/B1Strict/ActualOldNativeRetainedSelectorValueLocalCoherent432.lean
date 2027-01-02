import OriginalActualNativeCurvatureChord851
import OriginalActualPhysicalRowsBuild851
/-! Original retained selector finite determining ball: every outside
true compact chord test is automatic on the same selector delay.
Preserves all local positive AND negative tests and equality thresholds. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualPhysicalRowsBuild851 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
theorem actualOldNativeRetainedCompactChordBound432 (U:SU2):chord U≤2:=by
  have hu:=physicalUnitNorm U
  have hlow:-1≤(fundamental U 0 0).re:=by
    by_contra! h
    have hsq:1<(fundamental U 0 0).re^2:=by nlinarith only [h,sq_nonneg ((fundamental U 0 0).re+1)]
    nlinarith only [hu,hsq,sq_nonneg (fundamental U 0 0).im,sq_nonneg (fundamental U 0 1).re,sq_nonneg (fundamental U 0 1).im]
  have hs:=chord_sq U
  have h0:0≤chord U:=Real.sqrt_nonneg _
  nlinarith only [hs,hlow,h0,sq_nonneg (chord U-2)]
variable {F:Type}[Fintype F]
theorem actualOldNativeRetainedSelectorValueLocalCoherent432(t rsel R:ℝ)(ht:0<t)(hs:0<rsel)
    (hdelay:rsel*Real.log (2/t)≤R)(d:F→F→ℝ)(U V:F→SU2)(p:F)
    (hRead:∀q:F,d p q≤R→U q=V q):
    retained t rsel d (fun q=>chord (U q)) p=retained t rsel d (fun q=>chord (V q)) p:=by
  have hout(q:F)(hq:R<d p q):2≤t*Real.exp (d p q/rsel):=by
    have hlog:Real.log (2/t)≤d p q/rsel:=(le_div_iff₀ hs).2 (by linarith only [hdelay,hq])
    have hE:=Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (div_pos (by norm_num) ht)] at hE
    exact (div_le_iff₀ ht).mp hE |>.trans_eq (mul_comm _ _)
  apply Bool.eq_iff_iff.mpr
  rw [retained_iff,retained_iff]
  constructor <;> intro h q <;> by_cases hq:d p q≤R
  · rw [←hRead q hq]; exact h q
  · exact (actualOldNativeRetainedCompactChordBound432 _).trans (hout q (lt_of_not_ge hq))
  · rw [hRead q hq]; exact h q
  · exact (actualOldNativeRetainedCompactChordBound432 _).trans (hout q (lt_of_not_ge hq))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRetainedSelectorValueLocalCoherent432

#print axioms Step17Source.Occupied.Marked.actualOldNativeRetainedCompactChordBound432
