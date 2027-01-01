import ActualOldUniformModifiedInvBounds432
import ActualHistoryHermitianSpectralBounds432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.Elementwise
theorem actualOldModifiedHistoryHinvPosDefReal432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(σ:ℝ)(hσ:0≤σ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    (actualModifiedHinv (actualOldDiagonalHistory432 steps) σ p).PosDef:=by
  let Hi:Matrix HistTwo HistTwo ℂ:=(actualRegularHsymbol (actualOldDiagonalHistory432 steps) p)⁻¹
  let D:=histDnext 2 p
  have hHi:Hi.PosDef:=(actualOldDiagonalHistoryHPosDefReal432 steps hL hκ p hp).inv
  have hD:(D*Hi)ᴴ*(D*Hi)=(Hi*histDnextStar 2 p*D*Hi):=by
    rw [Matrix.conjTranspose_mul,hHi.1,
      ←actualHistDnextRealStar432 2 p (fun i=>(hp i).1)]
    simp [Matrix.mul_assoc,D]
  have hPSD:(Hi*histDnextStar 2 p*D*Hi).PosSemidef:=by
    rw [←hD]
    exact Matrix.posSemidef_conjTranspose_mul_self (D*Hi)
  exact hHi.add_posSemidef (hPSD.smul (by exact_mod_cast hσ : (0:ℂ)≤(σ:ℂ)))

def actualOldHistUniformModifiedInvDetUpper432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  (Nat.factorial (Fintype.card HistTwo):ℝ)*
    (actualOldHistUniformModifiedInvEntryConst432 J κmin σ)^(Fintype.card HistTwo)

def actualOldHistUniformModifiedInvDetLower432 (J:ℕ)(κmin:ℝ):ℝ:=
  (actualOldHistUniformModifiedInvLower432 J κmin)^(Fintype.card HistTwo)

def actualOldHistUniformModifiedWidth432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  actualHistoryUniformShrinkWidth432 (actualOldHistUniformHWidth432 J κmin)
    (actualOldHistUniformModifiedInvDetUpper432 J κmin σ)
    (actualOldHistUniformModifiedInvDetLower432 J κmin)

def actualOldHistUniformModifiedEntryUpper432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  (Nat.factorial (Fintype.card HistTwo):ℝ)*
    (max (actualOldHistUniformModifiedInvEntryConst432 J κmin σ) 1)^(Fintype.card HistTwo)/
      (actualOldHistUniformModifiedInvDetLower432 J κmin/2)

theorem actualOldHistUniformModifiedInvEntryConstPositive432 (J:ℕ)(κmin σ:ℝ)(hmin:0<κmin)(hσ:0≤σ):
    0<actualOldHistUniformModifiedInvEntryConst432 J κmin σ:=by
  have h:=actualOldHistUniformMetricLowerPositive432 J κmin hmin
  unfold actualOldHistUniformModifiedInvEntryConst432
  exact add_pos_of_pos_of_nonneg (inv_pos.mpr h) (by positivity)

theorem actualOldHistUniformModifiedInvLowerPositive432 (J:ℕ)(κmin:ℝ)(hmin:0<κmin):
    0<actualOldHistUniformModifiedInvLower432 J κmin:=
  inv_pos.mpr (actualOldHistUniformMetricUpperPositive432 J κmin hmin)

theorem actualOldDiagonalHistoryUniformRegularDetNonzero432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualOldHistUniformHWidth432 J κmin)):
    (actualRegularHsymbol (actualOldDiagonalHistory432 steps) p).det≠0:=by
  rw [actualRegularHsymbol,Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro I _
  exact norm_pos_iff.mp ((actualOldHistUniformMetricLowerPositive432 J κmin hmin).trans_le
    (actualOldDiagonalHistoryUniformMetricEntryBounds432 J steps hA hJ κmin hmin hκ p hp I).1)

theorem actualOldDiagonalHistoryUniformModifiedDetNonzero432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(σ:ℝ)(hσ:0≤σ):
    0<actualOldHistUniformModifiedWidth432 J κmin σ∧
    actualOldHistUniformModifiedWidth432 J κmin σ≤actualOldHistUniformHWidth432 J κmin/2∧
    ∀p∈actualHistoryComplexBox432 (actualOldHistUniformModifiedWidth432 J κmin σ),
      actualOldHistUniformModifiedInvDetLower432 J κmin/2≤
        ‖(actualModifiedHinv (actualOldDiagonalHistory432 steps) σ p).det‖:=by
  let S:=actualOldDiagonalHistory432 steps
  let f:=fun p=>(actualModifiedHinv S σ p).det
  obtain ⟨hw,hw',hH⟩:=actualOldDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hv,hv',hP⟩:=actualOldDiagonalHistoryUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  have hMetric:=actualOldDiagonalHistoryUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
  have hConst:=actualOldHistUniformModifiedInvEntryConstPositive432 J κmin σ hmin hσ
  have hLow:=actualOldHistUniformModifiedInvLowerPositive432 J κmin hmin
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  apply actualHistoryUniformRealLowerAtWidth432 f _ _ _ hw
  · unfold actualOldHistUniformModifiedInvDetUpper432; positivity
  · unfold actualOldHistUniformModifiedInvDetLower432; positivity
  · intro p hp
    exact actualHistoryMatrixDetAnalyticAt432 _ p
      (actualModifiedHistoryHinvAnalyticAt432 S σ p (hMetric.2.2.1 p hp)
        (actualOldDiagonalHistoryUniformRegularDetNonzero432 J steps hA hJ κmin hmin hκ p hp))
  · intro p hp
    exact actualHistoryMatrixDetEntryBound432 _ _ hConst.le
      (actualOldDiagonalHistoryUniformModifiedInvEntryUpper432 J steps hA hJ κmin hmin hκ σ hσ p hp)
  · intro p hp hr
    have hCube:ActualHistoryRealCube432 p:=fun i=>⟨hr i,
      (hp i).1.trans (by linarith [Real.pi_gt_three])⟩
    have hPos:=actualOldModifiedHistoryHinvPosDefReal432 steps hL hκ0 σ hσ p hCube
    exact actualHistHermitianDetLower432 _ hPos.1 _ hLow.le
      (actualOldDiagonalHistoryUniformModifiedInvShiftPSD432 J steps hA hJ κmin hmin hκ σ hσ p hp hr)

/-- Actual uniform Hmod entries and holomorphic local box. -/
theorem actualOldDiagonalHistoryUniformModifiedMetric432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(σ:ℝ)(hσ:0≤σ):
    0<actualOldHistUniformModifiedWidth432 J κmin σ∧
      ∀p∈actualHistoryComplexBox432 (actualOldHistUniformModifiedWidth432 J κmin σ),
        AnalyticAt ℂ (actualModifiedH (actualOldDiagonalHistory432 steps) σ) p∧
        ∀i j,‖actualModifiedH (actualOldDiagonalHistory432 steps) σ p i j‖≤
          actualOldHistUniformModifiedEntryUpper432 J κmin σ:=by
  obtain ⟨hw,hw',hD⟩:=actualOldDiagonalHistoryUniformModifiedDetNonzero432 J steps hA hJ κmin hmin hκ σ hσ
  obtain ⟨hv,hv',hH⟩:=actualOldDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  have hMetric:=actualOldDiagonalHistoryUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
  have hConst:=actualOldHistUniformModifiedInvEntryConstPositive432 J κmin σ hmin hσ
  have hLow:=actualOldHistUniformModifiedInvLowerPositive432 J κmin hmin
  have hDet:0<actualOldHistUniformModifiedInvDetLower432 J κmin/2:=by
    unfold actualOldHistUniformModifiedInvDetLower432; positivity
  refine ⟨hw,?_⟩
  intro p hp
  have hpH:p∈actualHistoryComplexBox432 (actualOldHistUniformHWidth432 J κmin):=by
    intro i
    exact ⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le (by linarith)⟩
  constructor
  · exact actualModifiedHistoryHAnalyticAt432 _ σ p (hMetric.2.2.1 p hpH)
      (actualOldDiagonalHistoryUniformRegularDetNonzero432 J steps hA hJ κmin hmin hκ p hpH)
      (norm_pos_iff.mp (hDet.trans_le (hD p hp)))
  · intro i j
    exact actualHistoryMatrixInverseEntryBound432 _ _ _ hConst.le hDet (hD p hp)
      (actualOldDiagonalHistoryUniformModifiedInvEntryUpper432 J steps hA hJ κmin hmin hκ σ hσ p hpH) i j


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistoryUniformModifiedMetric432
