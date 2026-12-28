import XuGap.OddApproximation

/-!
# Compact spacetime smears converge to the time smear with no output cutoff
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    (X : ContinuumSector S L ι) (e : GapScale) {r : ℝ}
    (b : ContDiffBump (0:Spatial)) (u : ShortSeed r) (i : ι)

def ContinuumSector.oddColumn (f : TimeTest) : H →L[ℂ] H :=
  (S.oddCuts X.ground e).column (sliceOrigin_growth S e (X.fields.form i)) f

theorem ContinuumSector.odd_entry (j : ℕ) (x v : H) :
    ⟪x,(S.rescale e).resolution.band j
      ((X.fields.smear i (scaledTest e b u.f u.support 0)).act (S.lowInput e v))⟫_ℂ =
      ⟪x,(((S.oddCuts X.ground e).transfer
        ((sliceOrigin_growth S e (X.fields.form i)).average b)).part u.f j 0) v⟫_ℂ := by
  let f := scaledTest e b u.f u.support 0
  let p := S.oddCuts X.ground e
  let w := (sliceOrigin_growth S e (X.fields.form i)).average b
  have hf := scaledTest_compact e b u.f u.support 0
  rw [← (S.rescale e).band_self]
  change ⟪(S.sliceInput e j x : H),((X.fields.smear i f).act (S.lowInput e v) : H)⟫_ℂ =
    ⟪x,(p.transfer w).part u.f j 0 v⟫_ℂ
  rw [X.fields.sample i f hf,dilated_integral
    (X.sample_integrable i f hf (S.sliceInput e j x) (S.lowInput e v)) e.property.1,
    p.term w,operator_inner_integral (p.integrable w u.f j)]
  apply integral_congr_ae
  filter_upwards with s
  dsimp only [p]
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,JointSpectrum.odd_average,
    spatialAverage,operator_inner_integral (spatialAverage_integrable S _ b e j 0 s),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simpa only [sub_zero] using X.profile_value i e b u j 0 s y x v

theorem ContinuumSector.odd_regular (v : H) :
    ((X.fields.smear i (scaledTest e b u.f u.support 0)).act (S.lowInput e v) : H) =
    (S.oddCuts X.ground e).column ((sliceOrigin_growth S e (X.fields.form i)).average b) u.f v := by
  let p := S.oddCuts X.ground e
  let w := (sliceOrigin_growth S e (X.fields.form i)).average b
  have h := ((p.transfer w).summable u.f 0).hasSum.tendsto_sum_nat
  have k := (ContinuousLinearMap.apply ℂ H v).continuous.continuousAt.tendsto.comp h
  apply tendsto_nhds_unique ((S.rescale e).resolution.exhaustive _)
  refine k.congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply,map_sum,ContinuousLinearMap.apply_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact (ext_inner_left ℂ (fun x => X.odd_entry e b u i j x v)).symm

theorem ContinuumSector.odd_limit (v : H) :
    Tendsto (fun n => ((X.fields.smear i (scaledTest e (spaceBump n) u.f u.support 0)).act
      (S.lowInput e v) : H)) atTop (𝓝 (X.oddColumn e i u.f v)) := by
  simp_rw [X.odd_regular]
  exact (ContinuousLinearMap.apply ℂ H v).continuous.continuousAt.tendsto.comp
    ((sliceOrigin_growth S e (X.fields.form i)).regularized_column X.ground u.f)

#print axioms XuGap.ContinuumSector.odd_entry
#print axioms XuGap.ContinuumSector.odd_regular
#print axioms XuGap.ContinuumSector.odd_limit

end XuGap
