import ActualOrdinaryBareUniformContourStage432
import ActualHistoryUniformContourDet432

/-! Ordinary-only actual positive contour resolvent determinant:
one uniform Cauchy strip for every real t and admitted history. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix

def actualBareEllContourMatrix432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(t:ℝ):Matrix HistTwo HistTwo ℂ:=
  actualEllContourPoint432 row t • (1:Matrix HistTwo HistTwo ℂ)-
    (actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) row.σfine p-(row.cdfine:ℂ) • 1)

/-- Literal physical real root spectral interval's determinant
consequence, not an independently selected matrix. -/
def actualBareUniformContourEntryCap432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  actualHistUniformContourPointCap432 row+
    actualBareUniformModifiedEntryUpper432 J κmin row.σfine+row.cdfine

def actualBareUniformContourDetUpper432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  (Nat.factorial (Fintype.card HistTwo):ℝ)*
    (actualBareUniformContourEntryCap432 J κmin row)^(Fintype.card HistTwo)

def actualBareUniformContourWidth432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  actualHistoryUniformShrinkWidth432 (actualBareUniformModifiedWidth432 J κmin row.σfine)
    (actualBareUniformContourDetUpper432 J κmin row) (actualHistUniformContourDetLower432 row)

theorem actualOrdinaryBareUniformContourDetRealLower432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualBareUniformModifiedWidth432 J κmin row.σfine))
    (hr:∀i,(p i).im=0)(t:ℝ):
    actualHistUniformContourDetLower432 row≤
      ‖(actualBareEllContourMatrix432 steps row p t).det‖:=by
  have hRoot:=actualBareEllStageRootIntervalFromUniformHistory432 J steps hA hJ κmin hmin hκ row hRow
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  obtain ⟨hw,hw',hD⟩:=actualOrdinaryBareUniformModifiedDetNonzero432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg
  obtain ⟨hv,hv',hH⟩:=actualOrdinaryBareUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hu,hu',hP⟩:=actualOrdinaryBareUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  have hReal:ActualHistoryRealCube432 p:=fun i=>⟨hr i,(hp i).1.trans (by linarith [Real.pi_gt_three])⟩
  have hpK:p∈actualHistoryRealCompact432 (3*Real.pi/2):=by
    refine ⟨fun i=>(p i).re,?_,?_⟩
    · constructor
      · intro i; linarith [(abs_lt.mp (hp i).1).1,Real.pi_gt_three]
      · intro i; linarith [(abs_lt.mp (hp i).1).2,Real.pi_gt_three]
    · funext i; apply Complex.ext <;> simp [actualHistoryRealEmbed432,hr i]
  let D:=actualBareEllModifiedDifference432 steps row p
  have hMod:=actualBareModifiedHistoryHPosDefReal432 steps hL hκ0 row.σfine hRow.σnonneg p hReal
  have hDherm:D.IsHermitian:=by
    unfold D actualBareEllModifiedDifference432
    exact hMod.1.sub (Matrix.isHermitian_one.smul (by simp : star (row.cdfine:ℂ)=(row.cdfine:ℂ)))
  change (row.fineRoot.lower/2)^(Fintype.card HistTwo)≤
    ‖(actualEllContourPoint432 row t • (1:Matrix HistTwo HistTwo ℂ)-D).det‖
  apply actualHistHermitianContourDetLower432 D hDherm _ _ (by positivity)
  intro i
  have hMem:(hDherm.eigenvalues i:ℂ)∈spectrum ℂ D:=by
    rw [hDherm.spectrum_eq_image_range]
    exact ⟨hDherm.eigenvalues i,⟨i,rfl⟩,rfl⟩
  obtain ⟨x,hx,hx',he⟩:=hRoot.spectral p hpK _ hMem
  rw [he]
  exact actualEllContourRealSpectralDistance432 row hRow.rootPos hRow.rootOrdered t x hx hx'

theorem actualOrdinaryBareUniformContourEntryUpper432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualBareUniformModifiedWidth432 J κmin row.σfine))
    (t:ℝ)(i j:HistTwo):
    ‖actualBareEllContourMatrix432 steps row p t i j‖≤actualBareUniformContourEntryCap432 J κmin row:=by
  have hMod:=(actualOrdinaryBareUniformModifiedMetric432 J steps hA hJ κmin hmin hκ
    row.σfine hRow.σnonneg).2 p hp
  have hId:‖(1:Matrix HistTwo HistTwo ℂ) i j‖≤1:=by
    by_cases h:i=j <;> simp [Matrix.one_apply,h]
  have hZ:=actualHistUniformContourPointUpper432 row hRow.rootPos hRow.rootOrdered t
  unfold actualBareEllContourMatrix432
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  calc
    _≤‖actualEllContourPoint432 row t*(1:Matrix HistTwo HistTwo ℂ) i j‖+
      (‖actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) row.σfine p i j‖+
       ‖(row.cdfine:ℂ)*(1:Matrix HistTwo HistTwo ℂ) i j‖):=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _≤_:=by
      rw [norm_mul,norm_mul,Complex.norm_real,abs_of_pos hRow.cdPos]
      exact (add_le_add (mul_le_mul hZ hId (norm_nonneg _) (by positivity))
        (add_le_add (hMod.2 i j) (mul_le_mul_of_nonneg_left hId hRow.cdPos.le))).trans_eq (by unfold actualBareUniformContourEntryCap432; ring)

theorem actualOrdinaryBareUniformContourAnalyticSafe432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (t:ℝ):
    0<actualBareUniformContourWidth432 J κmin row∧
    actualBareUniformContourWidth432 J κmin row≤actualBareUniformModifiedWidth432 J κmin row.σfine/2∧
    ∀p∈actualHistoryComplexBox432 (actualBareUniformContourWidth432 J κmin row),
      actualHistUniformContourDetLower432 row/2≤‖(actualBareEllContourMatrix432 steps row p t).det‖:=by
  have hMod:=actualOrdinaryBareUniformModifiedMetric432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg
  have hCap:0≤actualBareUniformContourEntryCap432 J κmin row:=by
    unfold actualBareUniformContourEntryCap432 actualHistUniformContourPointCap432 actualBareUniformModifiedEntryUpper432
    have hm:=hRow.rootPos
    have hM:=hm.trans_le hRow.rootOrdered
    have hc:=hRow.cdPos
    positivity
  apply actualHistoryUniformRealLowerAtWidth432 (fun p=>(actualBareEllContourMatrix432 steps row p t).det)
    _ _ _ hMod.1
  · unfold actualBareUniformContourDetUpper432; positivity
  · unfold actualHistUniformContourDetLower432
    have hm:=hRow.rootPos; positivity
  · intro p hp
    apply actualHistoryMatrixDetAnalyticAt432
    unfold actualBareEllContourMatrix432
    exact analyticAt_const.sub ((hMod.2 p hp).1.sub analyticAt_const)
  · intro p hp
    exact actualHistoryMatrixDetEntryBound432 _ _ hCap
      (actualOrdinaryBareUniformContourEntryUpper432 J steps hA hJ κmin hmin hκ row hRow p hp t)
  · intro p hp hr
    exact actualOrdinaryBareUniformContourDetRealLower432 J steps hA hJ κmin hmin hκ row hRow p hp hr t

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryBareUniformContourAnalyticSafe432
