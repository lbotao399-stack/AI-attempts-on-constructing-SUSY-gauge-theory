import ActualHistoryUniformContourStageInterval432
import ActualEllContourIntegrandAnalytic432

/-! Actual fixed-stage positive circular root contour det:
uniform real spectral separation and one shared complex
Cauchy width, independent of real parameter t and history. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix Matrix.Norms.Elementwise ComplexOrder

theorem actualHistHermitianContourDetLower432 {K:Type}[Fintype K][DecidableEq K]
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

theorem actualEllContourRealSpectralDistance432 (row:ActualOrdinaryRowConstants)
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
  linarith

def actualHistUniformContourPointCap432 (row:ActualOrdinaryRowConstants):ℝ:=
  row.fineRoot.lower+row.fineRoot.upper+1

def actualHistUniformContourEntryCap432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  actualHistUniformContourPointCap432 row+
    actualHistUniformModifiedEntryUpper432 J κmin row.σfine+row.cdfine

def actualHistUniformContourDetUpper432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  (Nat.factorial (Fintype.card HistTwo):ℝ)*
    (actualHistUniformContourEntryCap432 J κmin row)^(Fintype.card HistTwo)

def actualHistUniformContourDetLower432 (row:ActualOrdinaryRowConstants):ℝ:=
  (row.fineRoot.lower/2)^(Fintype.card HistTwo)

def actualHistUniformContourWidth432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):ℝ:=
  actualHistoryUniformShrinkWidth432 (actualHistUniformModifiedWidth432 J κmin row.σfine)
    (actualHistUniformContourDetUpper432 J κmin row) (actualHistUniformContourDetLower432 row)

theorem actualHistUniformContourPointUpper432 (row:ActualOrdinaryRowConstants)
    (hm:0<row.fineRoot.lower)(hM:row.fineRoot.lower≤row.fineRoot.upper)(t:ℝ):
    ‖actualEllContourPoint432 row t‖≤actualHistUniformContourPointCap432 row:=by
  have hU:0≤row.fineRoot.upper:=hm.le.trans hM
  unfold actualEllContourPoint432 actualHistUniformContourPointCap432
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity),Complex.norm_exp]
  have he:((2*Real.pi:ℂ)*Complex.I*(t:ℂ)).re=0:=by simp [Complex.mul_re,Complex.mul_im]
  rw [he,Real.exp_zero,mul_one]
  linarith

theorem actualDiagonalHistoryUniformContourDetRealLower432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualHistUniformModifiedWidth432 J κmin row.σfine))
    (hr:∀i,(p i).im=0)(t:ℝ):
    actualHistUniformContourDetLower432 row≤
      ‖(actualEllContourMatrix432 steps row p t).det‖:=by
  have hRoot:=actualEllStageRootIntervalFromUniformHistory432 J steps hA hJ κmin hmin hκ row hRow
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  obtain ⟨hw,hw',hD⟩:=actualDiagonalHistoryUniformModifiedDetNonzero432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg
  obtain ⟨hv,hv',hH⟩:=actualDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ
  obtain ⟨hu,hu',hP⟩:=actualDiagonalHistoryUniformPrincipalNonzero432 J steps hA hJ κmin hmin hκ
  have hReal:ActualHistoryRealCube432 p:=fun i=>⟨hr i,(hp i).1.trans (by linarith [Real.pi_gt_three])⟩
  have hpK:p∈actualHistoryRealCompact432 (3*Real.pi/2):=by
    refine ⟨fun i=>(p i).re,?_,?_⟩
    · constructor
      · intro i; linarith [(abs_lt.mp (hp i).1).1,Real.pi_gt_three]
      · intro i; linarith [(abs_lt.mp (hp i).1).2,Real.pi_gt_three]
    · funext i; apply Complex.ext <;> simp [actualHistoryRealEmbed432,hr i]
  let D:=actualEllModifiedDifference432 steps row p
  have hMod:=actualModifiedHistoryHPosDefReal432 steps hL hκ0 row.σfine hRow.σnonneg p hReal
  have hDherm:D.IsHermitian:=by
    unfold D actualEllModifiedDifference432
    exact hMod.1.sub (Matrix.isHermitian_one.smul (by simp : star (row.cdfine:ℂ)=(row.cdfine:ℂ)))
  change (row.fineRoot.lower/2)^(Fintype.card HistTwo)≤
    ‖(actualEllContourPoint432 row t • (1:Matrix HistTwo HistTwo ℂ)-D).det‖
  apply actualHistHermitianContourDetLower432 D hDherm _ _ (div_nonneg hRow.rootPos.le (by norm_num))
  intro i
  have hMem:(hDherm.eigenvalues i:ℂ)∈spectrum ℂ D:=by
    rw [hDherm.spectrum_eq_image_range]
    exact ⟨hDherm.eigenvalues i,⟨i,rfl⟩,rfl⟩
  obtain ⟨x,hx,hx',he⟩:=hRoot.spectral p hpK _ hMem
  rw [he]
  exact actualEllContourRealSpectralDistance432 row hRow.rootPos hRow.rootOrdered t x hx hx'

theorem actualDiagonalHistoryUniformContourEntryUpper432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualHistUniformModifiedWidth432 J κmin row.σfine))
    (t:ℝ)(i j:HistTwo):
    ‖actualEllContourMatrix432 steps row p t i j‖≤actualHistUniformContourEntryCap432 J κmin row:=by
  have hMod:=(actualDiagonalHistoryUniformModifiedMetric432 J steps hA hJ κmin hmin hκ
    row.σfine hRow.σnonneg).2 p hp
  have hId:‖(1:Matrix HistTwo HistTwo ℂ) i j‖≤1:=by
    by_cases h:i=j <;> simp [Matrix.one_apply,h]
  have hZ:=actualHistUniformContourPointUpper432 row hRow.rootPos hRow.rootOrdered t
  unfold actualEllContourMatrix432
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  calc
    _≤‖actualEllContourPoint432 row t*(1:Matrix HistTwo HistTwo ℂ) i j‖+
      (‖actualModifiedH (actualDiagonalHistory steps) row.σfine p i j‖+
       ‖(row.cdfine:ℂ)*(1:Matrix HistTwo HistTwo ℂ) i j‖):=
        (norm_sub_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
    _≤_:=by
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hRow.cdPos]
      exact (add_le_add (mul_le_mul hZ hId (norm_nonneg _) ((norm_nonneg _).trans hZ))
        (add_le_add (hMod.2 i j) (mul_le_mul_of_nonneg_left hId hRow.cdPos.le))).trans_eq (by unfold actualHistUniformContourEntryCap432; ring)

theorem actualDiagonalHistoryUniformContourAnalyticSafe432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (t:ℝ):
    0<actualHistUniformContourWidth432 J κmin row∧
    actualHistUniformContourWidth432 J κmin row≤actualHistUniformModifiedWidth432 J κmin row.σfine/2∧
    ∀p∈actualHistoryComplexBox432 (actualHistUniformContourWidth432 J κmin row),
      actualHistUniformContourDetLower432 row/2≤‖(actualEllContourMatrix432 steps row p t).det‖:=by
  have hMod:=actualDiagonalHistoryUniformModifiedMetric432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg
  have hCap:0≤actualHistUniformContourEntryCap432 J κmin row:=by
    unfold actualHistUniformContourEntryCap432 actualHistUniformContourPointCap432 actualHistUniformModifiedEntryUpper432
    have hm:=hRow.rootPos
    have hM:=hm.trans_le hRow.rootOrdered
    have hc:=hRow.cdPos
    have hLo:=actualHistUniformModifiedInvLowerPositive432 J κmin hmin
    unfold actualHistUniformModifiedInvDetLower432
    positivity
  apply actualHistoryUniformRealLowerAtWidth432 (fun p=>(actualEllContourMatrix432 steps row p t).det)
    _ _ _ hMod.1
  · unfold actualHistUniformContourDetUpper432; positivity
  · unfold actualHistUniformContourDetLower432
    have hm:=hRow.rootPos; positivity
  · intro p hp
    apply actualHistoryMatrixDetAnalyticAt432
    unfold actualEllContourMatrix432
    exact analyticAt_const.sub ((hMod.2 p hp).1.sub analyticAt_const)
  · intro p hp
    exact actualHistoryMatrixDetEntryBound432 _ _ hCap
      (actualDiagonalHistoryUniformContourEntryUpper432 J steps hA hJ κmin hmin hκ row hRow p hp t)
  · intro p hp hr
    exact actualDiagonalHistoryUniformContourDetRealLower432 J steps hA hJ κmin hmin hκ row hRow p hp hr t

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryUniformContourAnalyticSafe432
