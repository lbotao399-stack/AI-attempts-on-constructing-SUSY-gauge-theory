import ActualOldEllContourJointAndDerivative432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem actualOldModifiedHistoryHPosDefReal432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(σ:ℝ)(hσ:0≤σ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    (actualModifiedH (actualOldDiagonalHistory432 steps) σ p).PosDef:=
  (actualOldModifiedHistoryHinvPosDefReal432 steps hL hκ σ hσ p hp).inv

theorem actualOldHistHermitianContourDetLower432 {K:Type}[Fintype K][DecidableEq K]
    (A:Matrix K K ℂ)(hA:A.IsHermitian)(z:ℂ)(d:ℝ)(hd:0≤d)
    (hDist:∀i,d≤‖z-(hA.eigenvalues i:ℂ)‖):
    d^(Fintype.card K)≤‖(z • (1:Matrix K K ℂ)-A).det‖:=by
  have hscalar:Matrix.scalar K z=z • (1:Matrix K K ℂ):=by
    ext i j
    by_cases h:i=j <;> simp [Matrix.scalar,Matrix.diagonal_apply,Matrix.one_apply,h]
  have hDet:(z • (1:Matrix K K ℂ)-A).det=
      ∏i:K,(z-(hA.eigenvalues i:ℂ)):=by
    rw [←hscalar,←Matrix.eval_charpoly,hA.charpoly_eq]
    simp [Polynomial.eval_prod]
  rw [hDet,norm_prod,←show (∏i:K,d)=d^(Fintype.card K) by simp]
  exact Finset.prod_le_prod (fun i _=>hd) (fun i _=>hDist i)

theorem actualOldEllContourRealSpectralDistance432 (row:ActualOrdinaryRowConstants)
    (hm:0<row.fineRoot.lower)(hM:row.fineRoot.lower≤row.fineRoot.upper)
    (t x:ℝ)(hx:row.fineRoot.lower≤x)(hx':x≤row.fineRoot.upper):
    row.fineRoot.lower/2≤‖actualEllContourPoint432 row t-(x:ℂ)‖:=by
  let z:=actualEllContourPoint432 row t
  let c:ℝ:=(row.fineRoot.lower+row.fineRoot.upper)/2
  have h:=actualEllContourDistance432 row (hm.le.trans hM) t
  have hb:|x-c|≤(row.fineRoot.upper-row.fineRoot.lower)/2:=abs_le.mpr ⟨by dsimp [c]; linarith,by dsimp [c]; linarith⟩
  have ht:‖z-(c:ℂ)‖≤‖z-(x:ℂ)‖+‖(x:ℂ)-(c:ℂ)‖:=by
    calc
      _=‖(z-(x:ℂ))+((x:ℂ)-(c:ℂ))‖:=by congr 1; ring
      _≤_:=norm_add_le _ _
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at ht
  change ‖z-(c:ℂ)‖=row.fineRoot.upper/2 at h
  change row.fineRoot.lower/2≤‖z-(x:ℂ)‖
  linarith

def actualOldHistUniformContourPointCap432 (row:ActualOrdinaryRowConstants):ℝ:=
  row.fineRoot.lower+row.fineRoot.upper+1

def actualOldHistUniformContourEntryCap432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  actualOldHistUniformContourPointCap432 row+
    actualOldHistUniformModifiedEntryUpper432 J κmin row.σfine+row.cdfine

def actualOldHistUniformContourDetUpper432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  (Nat.factorial (Fintype.card HistTwo):ℝ)*
    (actualOldHistUniformContourEntryCap432 J κmin row)^(Fintype.card HistTwo)

def actualOldHistUniformContourDetLower432 (row:ActualOrdinaryRowConstants):ℝ:=
  (row.fineRoot.lower/2)^(Fintype.card HistTwo)

def actualOldHistUniformContourWidth432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  actualHistoryUniformShrinkWidth432 (actualOldHistUniformModifiedWidth432 J κmin row.σfine)
    (actualOldHistUniformContourDetUpper432 J κmin row) (actualOldHistUniformContourDetLower432 row)

theorem actualOldHistUniformContourPointUpper432 (row:ActualOrdinaryRowConstants)
    (hm:0<row.fineRoot.lower)(hM:row.fineRoot.lower≤row.fineRoot.upper)(t:ℝ):
    ‖actualEllContourPoint432 row t‖≤actualOldHistUniformContourPointCap432 row:=by
  have hU:0≤row.fineRoot.upper:=hm.le.trans hM
  unfold actualEllContourPoint432 actualOldHistUniformContourPointCap432
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity),Complex.norm_exp]
  have he:((2*Real.pi:ℂ)*Complex.I*(t:ℂ)).re=0:=by simp [Complex.mul_re,Complex.mul_im]
  rw [he,Real.exp_zero,mul_one]
  linarith

theorem actualOldDiagonalHistoryUniformContourDetRealLower432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualOldHistUniformModifiedWidth432 J κmin row.σfine))
    (hr:∀i,(p i).im=0)(t:ℝ):
    actualOldHistUniformContourDetLower432 row≤
      ‖(actualOldEllContourMatrix432 steps row p t).det‖:=by
  have hm:=hRow.rootPos
  have hRoot:=actualOldEllStageRootIntervalFromUniformHistory432 J steps hA hJ κmin hmin hκ row hRow
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  obtain ⟨hw,hw',hD⟩:=actualOldDiagonalHistoryUniformModifiedDetNonzero432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg
  obtain ⟨hv,hv',hH⟩:=actualOldDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hu,hu',hP⟩:=actualOldDiagonalHistoryUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  have hReal:ActualHistoryRealCube432 p:=fun i=>⟨hr i,(hp i).1.trans (by linarith [Real.pi_gt_three])⟩
  have hpK:p∈actualHistoryRealCompact432 (3*Real.pi/2):=by
    refine ⟨fun i=>(p i).re,?_,?_⟩
    · constructor
      · intro i; linarith [(abs_lt.mp (hp i).1).1,Real.pi_gt_three]
      · intro i; linarith [(abs_lt.mp (hp i).1).2,Real.pi_gt_three]
    · funext i; apply Complex.ext <;> simp [actualHistoryRealEmbed432,hr i]
  let D:=actualOldEllModifiedDifference432 steps row p
  have hMod:=actualOldModifiedHistoryHPosDefReal432 steps hL hκ0 row.σfine hRow.σnonneg p hReal
  have hDherm:D.IsHermitian:=by
    unfold D actualOldEllModifiedDifference432
    exact hMod.1.sub (Matrix.isHermitian_one.smul (by simp : star (row.cdfine:ℂ)=(row.cdfine:ℂ)))
  change (row.fineRoot.lower/2)^(Fintype.card HistTwo)≤
    ‖(actualEllContourPoint432 row t • (1:Matrix HistTwo HistTwo ℂ)-D).det‖
  apply actualOldHistHermitianContourDetLower432 D hDherm _ _ (by positivity)
  intro i
  have hMem:(hDherm.eigenvalues i:ℂ)∈spectrum ℂ D:=by
    rw [hDherm.spectrum_eq_image_range]
    exact ⟨hDherm.eigenvalues i,⟨i,rfl⟩,rfl⟩
  obtain ⟨x,hx,hx',he⟩:=hRoot.spectral p hpK _ hMem
  rw [he]
  exact actualOldEllContourRealSpectralDistance432 row hRow.rootPos hRow.rootOrdered t x hx hx'

theorem actualOldDiagonalHistoryUniformContourEntryUpper432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualOldHistUniformModifiedWidth432 J κmin row.σfine))
    (t:ℝ)(i j:HistTwo):
    ‖actualOldEllContourMatrix432 steps row p t i j‖≤actualOldHistUniformContourEntryCap432 J κmin row:=by
  have hMod:=(actualOldDiagonalHistoryUniformModifiedMetric432 J steps hA hJ κmin hmin hκ
    row.σfine hRow.σnonneg).2 p hp
  have hId:‖(1:Matrix HistTwo HistTwo ℂ) i j‖≤1:=by
    by_cases h:i=j <;> simp [Matrix.one_apply,h]
  have hPos:=hRow.rootPos
  have hUpper:=hPos.trans_le hRow.rootOrdered
  have hCapPos:0≤actualOldHistUniformContourPointCap432 row:=by unfold actualOldHistUniformContourPointCap432; positivity
  have hZ:=actualOldHistUniformContourPointUpper432 row hRow.rootPos hRow.rootOrdered t
  unfold actualOldEllContourMatrix432
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  calc
    _≤‖actualEllContourPoint432 row t*(1:Matrix HistTwo HistTwo ℂ) i j‖+
      (‖actualModifiedH (actualOldDiagonalHistory432 steps) row.σfine p i j‖+
       ‖(row.cdfine:ℂ)*(1:Matrix HistTwo HistTwo ℂ) i j‖):=
        (norm_sub_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
    _≤_:=by
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hRow.cdPos]
      exact (add_le_add (mul_le_mul hZ hId (norm_nonneg _) hCapPos)
        (add_le_add (hMod.2 i j) (mul_le_mul_of_nonneg_left hId hRow.cdPos.le))).trans_eq (by unfold actualOldHistUniformContourEntryCap432; ring)

theorem actualOldDiagonalHistoryUniformContourAnalyticSafe432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (t:ℝ):
    0<actualOldHistUniformContourWidth432 J κmin row∧
    actualOldHistUniformContourWidth432 J κmin row≤actualOldHistUniformModifiedWidth432 J κmin row.σfine/2∧
    ∀p∈actualHistoryComplexBox432 (actualOldHistUniformContourWidth432 J κmin row),
      actualOldHistUniformContourDetLower432 row/2≤‖(actualOldEllContourMatrix432 steps row p t).det‖:=by
  have hMod:=actualOldDiagonalHistoryUniformModifiedMetric432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg
  have hCap:0≤actualOldHistUniformContourEntryCap432 J κmin row:=by
    unfold actualOldHistUniformContourEntryCap432 actualOldHistUniformContourPointCap432 actualOldHistUniformModifiedEntryUpper432
    have hm:=hRow.rootPos
    have hM:=hm.trans_le hRow.rootOrdered
    have hc:=hRow.cdPos
    have hE:=actualOldHistUniformModifiedInvLowerPositive432 J κmin hmin
    try unfold actualOldHistUniformModifiedInvDetLower432
    positivity
  apply actualHistoryUniformRealLowerAtWidth432 (fun p=>(actualOldEllContourMatrix432 steps row p t).det)
    _ _ _ hMod.1
  · unfold actualOldHistUniformContourDetUpper432; positivity
  · unfold actualOldHistUniformContourDetLower432
    have hm:=hRow.rootPos; positivity
  · intro p hp
    apply actualHistoryMatrixDetAnalyticAt432
    unfold actualOldEllContourMatrix432
    exact analyticAt_const.sub ((hMod.2 p hp).1.sub analyticAt_const)
  · intro p hp
    exact actualHistoryMatrixDetEntryBound432 _ _ hCap
      (actualOldDiagonalHistoryUniformContourEntryUpper432 J steps hA hJ κmin hmin hκ row hRow p hp t)
  · intro p hp hr
    exact actualOldDiagonalHistoryUniformContourDetRealLower432 J steps hA hJ κmin hmin hκ row hRow p hp hr t


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistoryUniformContourAnalyticSafe432
