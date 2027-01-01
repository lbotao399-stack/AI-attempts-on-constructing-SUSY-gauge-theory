import ActualOldUniformContourDet432
import ActualPositiveContourSpectralRoot432

/-! Actual original OLD doubled positive-row symbol J, using
its literal contour, exact physical spectral interval, and
direct physical cd row. No independent square root. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix ComplexOrder MatrixOrder

theorem actualOldUniformJGram432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryRealCompact432 (3*Real.pi/2)):
    (actualJSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p)ᴴ *
      actualJSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p=
      actualModifiedH (actualOldDiagonalHistory432 steps) row.σfine p:=by
  let S:=actualOldDiagonalHistory432 steps
  let H:=actualModifiedH S row.σfine
  let B:=actualOldEllModifiedDifference432 steps row
  let E:=actualEllSymbol S row.σfine row.cdfine row.fineRoot p
  have hReal:=actualHistoryRealCompactInsideCube432 _ hp
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  have hMod:=actualOldModifiedHistoryHPosDefReal432 steps hL hκ0 row.σfine hRow.σnonneg p hReal
  have hHerm:(B p).IsHermitian:=by
    unfold B actualOldEllModifiedDifference432
    exact hMod.1.sub (Matrix.isHermitian_one.smul (by simp : star (row.cdfine:ℂ)=(row.cdfine:ℂ)))
  have hRoot:=actualOldEllStageRootIntervalFromUniformHistory432 J steps hA hJ κmin hmin hκ row hRow
  have hEig (i:HistTwo):row.fineRoot.lower≤hHerm.eigenvalues i∧hHerm.eigenvalues i≤row.fineRoot.upper:=by
    have hMem:(hHerm.eigenvalues i:ℂ)∈spectrum ℂ (B p):=by
      rw [hHerm.spectrum_eq_image_range]
      exact ⟨hHerm.eigenvalues i,⟨i,rfl⟩,rfl⟩
    obtain ⟨x,hx,hx',he⟩:=hRoot.spectral p hp _ hMem
    have he':hHerm.eigenvalues i=x:=by exact_mod_cast he
    exact ⟨he' ▸ hx,he' ▸ hx'⟩
  have hE:star E*E=B p:=actualPositiveContourRootGram432 row.fineRoot.lower row.fineRoot.upper B p
      hRow.rootPos hHerm (fun i=>(hEig i).1) (fun i=>(hEig i).2)
  ext i j
  change ((actualJSymbol S row.σfine row.cdfine row.fineRoot p)ᴴ *
      actualJSymbol S row.σfine row.cdfine row.fineRoot p) i j=H p i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp only [Matrix.conjTranspose_apply,actualJSymbol]
  have hDir:(∑x:HistTwo,star (if x=i then (Real.sqrt row.cdfine:ℂ) else 0)*
      (if x=j then (Real.sqrt row.cdfine:ℂ) else 0))=(row.cdfine:ℂ)*(1:Matrix HistTwo HistTwo ℂ) i j:=by
    by_cases h:i=j
    · subst j
      simp [Matrix.one_apply,←Complex.ofReal_mul,←pow_two]
      exact_mod_cast Real.sq_sqrt hRow.cdPos.le
    · simp [Matrix.one_apply,h,Ne.symm h]
  rw [hDir]
  change (row.cdfine:ℂ)*(1:Matrix HistTwo HistTwo ℂ) i j+(star E*E) i j=H p i j
  rw [hE]
  simp only [B,actualOldEllModifiedDifference432,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  change (row.cdfine:ℂ)*(1:Matrix HistTwo HistTwo ℂ) i j+((H p) i j-(row.cdfine:ℂ)*(1:Matrix HistTwo HistTwo ℂ) i j)=H p i j
  ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldUniformJGram432
