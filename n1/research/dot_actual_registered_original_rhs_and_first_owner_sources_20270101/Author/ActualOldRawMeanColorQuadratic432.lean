import ActualOldRawProtectedWeakFrame432
import ActualOldNativeSinePathQuadratic432

/-! The actual iPauli curvature slots are the three literal
imaginary-vector quaternion coordinates (reverse order for
this source's basis). Thus the exact radial strikes control
physical colors, not an arbitrary matrix coordinate. Source-only. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open Step17Source.Occupied.Marked
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
  ActualNativeCurvatureChord851 ActualU1AdjointAlgebraU01
  ActualNativeQuaternionChord851 ActualPredictorTrueMean851
  ActualFrameRowMinimizer851
open scoped BigOperators
noncomputable section

def actualOldSineQuatIndex432(a:Fin 3):Fin 4:=![3,2,1] a

theorem actualOldSineQuatRead432(u:SU2)(a:Fin 3):
    curvature u a=qvec u (actualOldSineQuatIndex432 a):=by
  let z:=fundamental u 0 0
  let w:=fundamental u 0 1
  have hu:fundamental u=!![z,w;-star w,star z]:=fundamental_form u
  rcases colorCoeff_formula (fundamental u) with ⟨h0,h1,h2⟩
  unfold curvature
  fin_cases a <;> simp [actualOldSineQuatIndex432,qvec,h0,h1,h2,hu,Complex.conj_re,
    Complex.conj_im,Complex.neg_re,Complex.neg_im] <;> ring

theorem actualOldMeanSineColorStrike432{I:Type}[Fintype I]
    (X:I→SU2)(w:I→ℝ)(u:SU2)(E:ℝ)(h:‖qvec u-actualAvg X w‖≤E)(c:Fin 3):
    |curvature u c-∑i,w i*curvature (X i) c|≤E:=by
  have hh:=PiLp.norm_apply_le (qvec u-actualAvg X w) (actualOldSineQuatIndex432 c)
  refine ?_.trans h
  -- actual physical projection is a single coordinate of the actual mean
  simpa [actualOldSineQuatRead432,actualAvg,Real.norm_eq_abs] using hh

end
end XuGap.ActualOldReverseRawTaggedPredictor432
