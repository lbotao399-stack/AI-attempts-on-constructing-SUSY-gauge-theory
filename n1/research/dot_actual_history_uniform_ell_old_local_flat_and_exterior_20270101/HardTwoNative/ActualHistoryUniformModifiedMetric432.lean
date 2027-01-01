import ActualHistoryUniformModifiedInvBounds432
import ActualHistoryUniformBoxCauchyShrink432
import ActualHistoryInverseSpectrum432

/-! Literal actual Hmod gets one before-L analytic box via
uniform determinant Cauchy shrink and finite adjugate bounds.
Real spectrum is furnished by actual shifted PSD and trace. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise

def actualHistUniformModifiedInvDetUpper432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  (Nat.factorial (Fintype.card HistTwo):ℝ)*
    (actualHistUniformModifiedInvEntryConst432 J κmin σ)^(Fintype.card HistTwo)

def actualHistUniformModifiedInvDetLower432 (J:ℕ)(κmin:ℝ):ℝ:=
  (actualHistUniformModifiedInvLower432 J κmin)^(Fintype.card HistTwo)

def actualHistUniformModifiedWidth432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  actualHistoryUniformShrinkWidth432 (actualHistUniformHWidth432 J κmin)
    (actualHistUniformModifiedInvDetUpper432 J κmin σ)
    (actualHistUniformModifiedInvDetLower432 J κmin)

def actualHistUniformModifiedEntryUpper432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  (Nat.factorial (Fintype.card HistTwo):ℝ)*
    (max (actualHistUniformModifiedInvEntryConst432 J κmin σ) 1)^(Fintype.card HistTwo)/
      (actualHistUniformModifiedInvDetLower432 J κmin/2)

theorem actualHistUniformModifiedInvEntryConstPositive432 (J:ℕ)(κmin σ:ℝ)(hmin:0<κmin)(hσ:0≤σ):
    0<actualHistUniformModifiedInvEntryConst432 J κmin σ:=by
  have h:=actualHistUniformMetricLowerPositive432 J κmin hmin
  unfold actualHistUniformModifiedInvEntryConst432
  exact add_pos_of_pos_of_nonneg (inv_pos.mpr h) (by positivity)

theorem actualHistUniformModifiedInvLowerPositive432 (J:ℕ)(κmin:ℝ)(hmin:0<κmin):
    0<actualHistUniformModifiedInvLower432 J κmin:=
  inv_pos.mpr (actualHistUniformMetricUpperPositive432 J κmin hmin)

theorem actualDiagonalHistoryUniformRegularDetNonzero432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualHistUniformHWidth432 J κmin)):
    (actualRegularHsymbol (actualDiagonalHistory steps) p).det≠0:=by
  rw [actualRegularHsymbol,Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro I _
  exact norm_pos_iff.mp ((actualHistUniformMetricLowerPositive432 J κmin hmin).trans_le
    (actualDiagonalHistoryUniformMetricEntryBounds432 J steps hA hJ κmin hmin hκ p hp I).1)

theorem actualDiagonalHistoryUniformModifiedDetNonzero432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(σ:ℝ)(hσ:0≤σ):
    0<actualHistUniformModifiedWidth432 J κmin σ∧
    actualHistUniformModifiedWidth432 J κmin σ≤actualHistUniformHWidth432 J κmin/2∧
    ∀p∈actualHistoryComplexBox432 (actualHistUniformModifiedWidth432 J κmin σ),
      actualHistUniformModifiedInvDetLower432 J κmin/2≤
        ‖(actualModifiedHinv (actualDiagonalHistory steps) σ p).det‖:=by
  let S:=actualDiagonalHistory steps
  let f:=fun p=>(actualModifiedHinv S σ p).det
  obtain ⟨hw,hw',hH⟩:=actualDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hv,hv',hP⟩:=actualDiagonalHistoryUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  have hMetric:=actualDiagonalHistoryUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
  have hConst:=actualHistUniformModifiedInvEntryConstPositive432 J κmin σ hmin hσ
  have hLow:=actualHistUniformModifiedInvLowerPositive432 J κmin hmin
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  apply actualHistoryUniformRealLowerAtWidth432 f _ _ _ hw
  · unfold actualHistUniformModifiedInvDetUpper432; positivity
  · unfold actualHistUniformModifiedInvDetLower432; positivity
  · intro p hp
    exact actualHistoryMatrixDetAnalyticAt432 _ p
      (actualModifiedHistoryHinvAnalyticAt432 S σ p (hMetric.2.2.1 p hp)
        (actualDiagonalHistoryUniformRegularDetNonzero432 J steps hA hJ κmin hmin hκ p hp))
  · intro p hp
    exact actualHistoryMatrixDetEntryBound432 _ _ hConst.le
      (actualDiagonalHistoryUniformModifiedInvEntryUpper432 J steps hA hJ κmin hmin hκ σ hσ p hp)
  · intro p hp hr
    have hCube:ActualHistoryRealCube432 p:=fun i=>⟨hr i,
      (hp i).1.trans (by linarith [Real.pi_gt_three])⟩
    have hPos:=actualModifiedHistoryHinvPosDefReal432 steps hL hκ0 σ hσ p hCube
    exact actualHistHermitianDetLower432 _ hPos.1 _ hLow.le
      (actualDiagonalHistoryUniformModifiedInvShiftPSD432 J steps hA hJ κmin hmin hκ σ hσ p hp hr)

/-- Actual uniform Hmod entries and holomorphic local box. -/
theorem actualDiagonalHistoryUniformModifiedMetric432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(σ:ℝ)(hσ:0≤σ):
    0<actualHistUniformModifiedWidth432 J κmin σ∧
      ∀p∈actualHistoryComplexBox432 (actualHistUniformModifiedWidth432 J κmin σ),
        AnalyticAt ℂ (actualModifiedH (actualDiagonalHistory steps) σ) p∧
        ∀i j,‖actualModifiedH (actualDiagonalHistory steps) σ p i j‖≤
          actualHistUniformModifiedEntryUpper432 J κmin σ:=by
  obtain ⟨hw,hw',hD⟩:=actualDiagonalHistoryUniformModifiedDetNonzero432 J steps hA hJ κmin hmin hκ σ hσ
  obtain ⟨hv,hv',hH⟩:=actualDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  have hMetric:=actualDiagonalHistoryUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
  have hConst:=actualHistUniformModifiedInvEntryConstPositive432 J κmin σ hmin hσ
  have hLow:=actualHistUniformModifiedInvLowerPositive432 J κmin hmin
  have hDet:0<actualHistUniformModifiedInvDetLower432 J κmin/2:=by
    unfold actualHistUniformModifiedInvDetLower432; positivity
  refine ⟨hw,?_⟩
  intro p hp
  have hpH:p∈actualHistoryComplexBox432 (actualHistUniformHWidth432 J κmin):=by
    intro i
    exact ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le (by linarith)⟩
  constructor
  · exact actualModifiedHistoryHAnalyticAt432 _ σ p (hMetric.2.2.1 p hpH)
      (actualDiagonalHistoryUniformRegularDetNonzero432 J steps hA hJ κmin hmin hκ p hpH)
      (norm_pos_iff.mp (hDet.trans_le (hD p hp)))
  · intro i j
    exact actualHistoryMatrixInverseEntryBound432 _ _ _ hConst.le hDet (hD p hp)
      (actualDiagonalHistoryUniformModifiedInvEntryUpper432 J steps hA hJ κmin hmin hκ σ hσ p hpH) i j

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryUniformModifiedMetric432
