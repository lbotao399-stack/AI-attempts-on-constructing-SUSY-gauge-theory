import ActualOrdinaryBareUniformContourStage432
import ActualHistoryPositiveRowGram432

/-! Literal ordinary-only flagship positive ell and direct J Gram.
True raw H d1 equivalence uses already proved actual exterior
identity, not a chosen arbitrary inverse. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped Matrix BigOperators

theorem actualOrdinaryBareUniformEllGram432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryRealCompact432 (3*Real.pi/2)):
    star (actualEllSymbol (actualOrdinaryBareDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p)*
      actualEllSymbol (actualOrdinaryBareDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p=
      actualBareEllModifiedDifference432 steps row p:=by
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  obtain ⟨hr,hx⟩:=actualHistRealCompactCoordinates432 p hp
  have hReal:ActualHistoryRealCube432 p:=fun i=>⟨hr i,(hx i).trans_lt (by linarith [Real.pi_pos])⟩
  have hM:=actualBareModifiedHistoryHPosDefReal432 steps hL hκ0 row.σfine hRow.σnonneg p hReal
  let D:=actualBareEllModifiedDifference432 steps row
  have hD:(D p).IsHermitian:=by
    unfold D actualBareEllModifiedDifference432
    exact hM.1.sub (Matrix.isHermitian_one.smul (by simp : star (row.cdfine:ℂ)=(row.cdfine:ℂ)))
  have hRoot:=actualBareEllStageRootIntervalFromUniformHistory432 J steps hA hJ κmin hmin hκ row hRow
  have hBounds:∀i,row.fineRoot.lower≤hD.eigenvalues i ∧ hD.eigenvalues i≤row.fineRoot.upper:=by
    intro i
    have hMem:(hD.eigenvalues i:ℂ)∈spectrum ℂ (D p):=by
      rw [hD.spectrum_eq_image_range]
      exact ⟨hD.eigenvalues i,⟨i,rfl⟩,rfl⟩
    obtain ⟨x,hx,hx',he⟩:=hRoot.spectral p hp _ hMem
    have hEq:hD.eigenvalues i=x:=by exact_mod_cast he
    simpa [hEq] using And.intro hx hx'
  exact actualPositiveContourRootGram432 row.fineRoot.lower row.fineRoot.upper D p hRow.rootPos hD
    (fun i=>(hBounds i).1) (fun i=>(hBounds i).2)

theorem actualOrdinaryBareUniformJGram432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryRealCompact432 (3*Real.pi/2)):
    (actualJSymbol (actualOrdinaryBareDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p)ᴴ*
      actualJSymbol (actualOrdinaryBareDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p=
      actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) row.σfine p:=by
  let E:=actualEllSymbol (actualOrdinaryBareDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p
  let Jmat:=actualJSymbol (actualOrdinaryBareDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot p
  have hE:Eᴴ*E=actualBareEllModifiedDifference432 steps row p:=
    actualOrdinaryBareUniformEllGram432 J steps hA hJ κmin hmin hκ row hRow p hp
  have hJE:Jmatᴴ*Jmat=(row.cdfine:ℂ) • (1:Matrix HistTwo HistTwo ℂ)+Eᴴ*E:=by
    ext i j
    simp only [Jmat,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_sum_type,
      actualJSymbol,Sum.inl,Sum.inr,Matrix.add_apply,E]
    by_cases h:i=j
    · subst j
      simp [apply_ite,Matrix.smul_apply,Matrix.one_apply,Real.mul_self_sqrt hRow.cdPos.le]
    · simp [apply_ite,Matrix.smul_apply,Matrix.one_apply,h,ne_comm.mp h]
  rw [hJE,hE]
  unfold actualBareEllModifiedDifference432
  abel

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryBareUniformJGram432
