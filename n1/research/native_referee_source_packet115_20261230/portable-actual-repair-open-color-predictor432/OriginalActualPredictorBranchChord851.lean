import OriginalActualNativeSelectorCut851
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-! Original Lemma10.1 predictor branches. At the held common gauge,
minimizing mean is the actual nearest point of normalized connector
average in fundamental Euclidean coordinates. Fallback sample incurs
the actual threshold δ_Q, not a small-log assumption. -/
namespace XuGap.ActualPredictorBranchChord851
open ActualNativeCurvatureChord851 ActualNativeSelectorCut851 ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {I:Type}[Fintype I]

theorem sampleBranchChord (X:I→SU2)(w:I→ℝ)(hw:∀ i,0≤w i)(δ:ℝ)(hδ:0<δ)
    (hFailed:δ≤∑ i:I,w i*(chord (X i)^2/2))(Q:SU2):
    chord Q≤(2/δ)*(∑ i:I,w i*chord (X i)):=by
  have hpoint(i:I):chord (X i)^2/2≤chord (X i):=by
    have h0:0≤chord (X i):=Real.sqrt_nonneg _
    have h2:=actualCompactChordBound (X i)
    have hh:=mul_le_mul_of_nonneg_right h2 h0
    linarith only [hh]
  have hh:(∑ i:I,w i*(chord (X i)^2/2))≤∑ i:I,w i*chord (X i):=
    Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hpoint i) (hw i))
  have hp:=mul_le_mul_of_nonneg_left (hFailed.trans hh) (show 0≤2/δ by positivity)
  calc
    _≤2:=actualCompactChordBound Q
    _=(2/δ)*δ:=by field_simp [hδ.ne']
    _≤_:=hp

variable {V:Type}[NormedAddCommGroup V][NormedSpace ℝ V]
/-- Nearest-point projection of the actual connector average, compared
to identity. Full normalized weights used exactly once. -/
theorem meanBranchEuclidean (embed:SU2→V)(X:I→SU2)(w:I→ℝ)(hw:∀ i,0≤w i)
    (hsum:∑ i:I,w i=1)(Q:SU2)
    (hChord:∀ u:SU2,‖embed u-embed 1‖=chord u)
    (hNear:‖embed Q-∑ i:I,w i • embed (X i)‖≤‖embed 1-∑ i:I,w i • embed (X i)‖):
    chord Q≤2*(∑ i:I,w i*chord (X i)):=by
  let avg:V:=∑ i:I,w i • embed (X i)
  have havg:avg-embed 1=∑ i:I,w i • (embed (X i)-embed 1):=by
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,hsum,one_smul]
    rfl
  have hAvgNorm:‖avg-embed 1‖≤∑ i:I,w i*chord (X i):=by
    rw [havg]
    refine (norm_sum_le _ _).trans ?_
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw i),hChord]
  have hNear':‖embed Q-avg‖≤‖avg-embed 1‖:=by
    simpa only [norm_sub_rev] using hNear
  rw [←hChord]
  calc
    _=‖(embed Q-avg)+(avg-embed 1)‖:=by congr 1; abel
    _≤‖embed Q-avg‖+‖avg-embed 1‖:=norm_add_le _ _
    _≤_:=by linarith only [hNear',hAvgNorm]

end
end XuGap.ActualPredictorBranchChord851
#print axioms XuGap.ActualPredictorBranchChord851.sampleBranchChord
#print axioms XuGap.ActualPredictorBranchChord851.meanBranchEuclidean
