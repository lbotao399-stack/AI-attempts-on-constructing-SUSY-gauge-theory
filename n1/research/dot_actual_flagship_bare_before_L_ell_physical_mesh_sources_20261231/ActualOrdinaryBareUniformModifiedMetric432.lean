import ActualOrdinaryBareUniformModifiedInv432
import ActualHistoryUniformModifiedMetric432

/-! True ordinary-only modified H uniform determinant/entry
Cauchy strip, obtained from actual physical H and d2. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix ComplexOrder MatrixOrder

def actualBareUniformModifiedInvDetUpper432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  (Nat.factorial (Fintype.card HistTwo):ℝ)*
    (actualBareUniformModifiedInvEntryConst432 J κmin σ)^(Fintype.card HistTwo)

def actualBareUniformModifiedInvDetLower432 (J:ℕ)(κmin:ℝ):ℝ:=
  (actualBareUniformModifiedInvLower432 J κmin)^(Fintype.card HistTwo)

def actualBareUniformModifiedWidth432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  actualHistoryUniformShrinkWidth432 (actualBareUniformHWidth432 J κmin)
    (actualBareUniformModifiedInvDetUpper432 J κmin σ)
    (actualBareUniformModifiedInvDetLower432 J κmin)

def actualBareUniformModifiedEntryUpper432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  (Nat.factorial (Fintype.card HistTwo):ℝ)*
    (max (actualBareUniformModifiedInvEntryConst432 J κmin σ) 1)^(Fintype.card HistTwo)/
      (actualBareUniformModifiedInvDetLower432 J κmin/2)

theorem actualBareUniformModifiedInvEntryConstPositive432 (J:ℕ)(κmin σ:ℝ)(hmin:0<κmin)(hσ:0≤σ):
    0<actualBareUniformModifiedInvEntryConst432 J κmin σ:=by
  have h:=actualBareUniformMetricLowerPositive432 J κmin hmin
  unfold actualBareUniformModifiedInvEntryConst432
  exact add_pos_of_pos_of_nonneg (inv_pos.mpr h) (by positivity)

theorem actualBareUniformModifiedInvLowerPositive432 (J:ℕ)(κmin:ℝ)(hmin:0<κmin):
    0<actualBareUniformModifiedInvLower432 J κmin:=
  inv_pos.mpr (actualBareUniformMetricUpperPositive432 J κmin hmin)

theorem actualOrdinaryBareUniformRegularDetNonzero432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualBareUniformHWidth432 J κmin)):
    (actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps) p).det≠0:=by
  rw [actualRegularHsymbol,Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro I _
  exact norm_pos_iff.mp ((actualBareUniformMetricLowerPositive432 J κmin hmin).trans_le
    (actualOrdinaryBareUniformMetricEntryBounds432 J steps hA hJ κmin hmin hκ p hp I).1)

theorem actualOrdinaryBareUniformModifiedDetNonzero432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(σ:ℝ)(hσ:0≤σ):
    0<actualBareUniformModifiedWidth432 J κmin σ∧
    actualBareUniformModifiedWidth432 J κmin σ≤actualBareUniformHWidth432 J κmin/2∧
    ∀p∈actualHistoryComplexBox432 (actualBareUniformModifiedWidth432 J κmin σ),
      actualBareUniformModifiedInvDetLower432 J κmin/2≤
        ‖(actualModifiedHinv (actualOrdinaryBareDiagonalHistory432 steps) σ p).det‖:=by
  let S:=actualOrdinaryBareDiagonalHistory432 steps
  let f:=fun p=>(actualModifiedHinv S σ p).det
  obtain ⟨hw,hw',hH⟩:=actualOrdinaryBareUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hv,hv',hP⟩:=actualOrdinaryBareUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  have hMetric:=actualOrdinaryBareUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
  have hConst:=actualBareUniformModifiedInvEntryConstPositive432 J κmin σ hmin hσ
  have hLow:=actualBareUniformModifiedInvLowerPositive432 J κmin hmin
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  apply actualHistoryUniformRealLowerAtWidth432 f _ _ _ hw
  · unfold actualBareUniformModifiedInvDetUpper432; positivity
  · unfold actualBareUniformModifiedInvDetLower432; positivity
  · intro p hp
    exact actualHistoryMatrixDetAnalyticAt432 _ p
      (actualModifiedHistoryHinvAnalyticAt432 S σ p (hMetric.2.2.1 p hp)
        (actualOrdinaryBareUniformRegularDetNonzero432 J steps hA hJ κmin hmin hκ p hp))
  · intro p hp
    exact actualHistoryMatrixDetEntryBound432 _ _ hConst.le
      (actualOrdinaryBareUniformModifiedInvEntryUpper432 J steps hA hJ κmin hmin hκ σ hσ p hp)
  · intro p hp hr
    have hCube:ActualHistoryRealCube432 p:=fun i=>⟨hr i,
      (hp i).1.trans (by linarith [Real.pi_gt_three])⟩
    have hPos:=actualBareModifiedHistoryHinvPosDefReal432 steps hL hκ0 σ hσ p hCube
    exact actualHistHermitianDetLower432 _ hPos.1 _ hLow.le
      (actualOrdinaryBareUniformModifiedInvShiftPSD432 J steps hA hJ κmin hmin hκ σ hσ p hp hr)

/-- Actual uniform Hmod entries and holomorphic local box. -/
theorem actualOrdinaryBareUniformModifiedMetric432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(σ:ℝ)(hσ:0≤σ):
    0<actualBareUniformModifiedWidth432 J κmin σ∧
      ∀p∈actualHistoryComplexBox432 (actualBareUniformModifiedWidth432 J κmin σ),
        AnalyticAt ℂ (actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) σ) p∧
        ∀i j,‖actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) σ p i j‖≤
          actualBareUniformModifiedEntryUpper432 J κmin σ:=by
  obtain ⟨hw,hw',hD⟩:=actualOrdinaryBareUniformModifiedDetNonzero432 J steps hA hJ κmin hmin hκ σ hσ
  obtain ⟨hv,hv',hH⟩:=actualOrdinaryBareUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  have hMetric:=actualOrdinaryBareUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
  have hConst:=actualBareUniformModifiedInvEntryConstPositive432 J κmin σ hmin hσ
  have hLow:=actualBareUniformModifiedInvLowerPositive432 J κmin hmin
  have hDet:0<actualBareUniformModifiedInvDetLower432 J κmin/2:=by
    unfold actualBareUniformModifiedInvDetLower432; positivity
  refine ⟨hw,?_⟩
  intro p hp
  have hpH:p∈actualHistoryComplexBox432 (actualBareUniformHWidth432 J κmin):=by
    intro i
    exact ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le (by linarith)⟩
  constructor
  · exact actualModifiedHistoryHAnalyticAt432 _ σ p (hMetric.2.2.1 p hpH)
      (actualOrdinaryBareUniformRegularDetNonzero432 J steps hA hJ κmin hmin hκ p hpH)
      (norm_pos_iff.mp (hDet.trans_le (hD p hp)))
  · intro i j
    exact actualHistoryMatrixInverseEntryBound432 _ _ _ hConst.le hDet (hD p hp)
      (actualOrdinaryBareUniformModifiedInvEntryUpper432 J steps hA hJ κmin hmin hκ σ hσ p hpH) i j

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryBareUniformModifiedMetric432
