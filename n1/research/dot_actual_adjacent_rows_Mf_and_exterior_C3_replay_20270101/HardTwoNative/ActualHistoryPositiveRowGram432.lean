import ActualPositiveContourSpectralRoot432
import ActualHistoryExteriorD2D1432

/-! The actual positive ell contour gives the actual same-level
J*J=H̃; exterior d2d1=0 removes exactly the modifying complement
on physical gradients. This is the literal fine curvature Gram
needed by stationary q, not a bound on arbitrary truncated rows. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped Matrix BigOperators

theorem actualDiagonalHistoryUniformEllGram432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryRealCompact432 (3*Real.pi/2)):
    star (actualEllSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot p)*
      actualEllSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot p=
      actualEllModifiedDifference432 steps row p:=by
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  obtain ⟨hr,hx⟩:=actualHistRealCompactCoordinates432 p hp
  have hReal:ActualHistoryRealCube432 p:=fun i=>⟨hr i,(hx i).trans_lt (by linarith [Real.pi_pos])⟩
  have hM:=actualModifiedHistoryHPosDefReal432 steps hL hκ0 row.σfine hRow.σnonneg p hReal
  let D:=actualEllModifiedDifference432 steps row
  have hD:(D p).IsHermitian:=by
    unfold D actualEllModifiedDifference432
    exact hM.1.sub (Matrix.isHermitian_one.smul (by simp : star (row.cdfine:ℂ)=(row.cdfine:ℂ)))
  have hRoot:=actualEllStageRootIntervalFromUniformHistory432 J steps hA hJ κmin hmin hκ row hRow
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

theorem actualDiagonalHistoryUniformJGram432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryRealCompact432 (3*Real.pi/2)):
    (actualJSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot p)ᴴ*
      actualJSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot p=
      actualModifiedH (actualDiagonalHistory steps) row.σfine p:=by
  let E:=actualEllSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot p
  let Jmat:=actualJSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot p
  have hE:Eᴴ*E=actualEllModifiedDifference432 steps row p:=
    actualDiagonalHistoryUniformEllGram432 J steps hA hJ κmin hmin hκ row hRow p hp
  have hJE:Jmatᴴ*Jmat=(row.cdfine:ℂ) • (1:Matrix HistTwo HistTwo ℂ)+Eᴴ*E:=by
    ext i j
    simp only [Jmat,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_sum_type,
      actualJSymbol,Sum.inl,Sum.inr,Matrix.add_apply,E]
    by_cases h:i=j
    · subst j
      simp [apply_ite,Matrix.smul_apply,Matrix.one_apply,Real.mul_self_sqrt hRow.cdPos.le]
      rw [←Complex.ofReal_mul,Real.mul_self_sqrt hRow.cdPos.le]
    · simp [apply_ite,Matrix.smul_apply,Matrix.one_apply,h,ne_comm.mp h]
  rw [hJE,hE]
  unfold actualEllModifiedDifference432
  abel

/-- Modification leaves the exact original physical gradient
curvature form unchanged, since actual d2 d1=0. -/
theorem actualHistoryModifiedH_d1_432
    (S:ActualDiagonalPoleSplit)(σ:ℝ)(p:HistMomentum)
    (hH:IsUnit (actualRegularHsymbol S p))(hK:IsUnit (actualModifiedHinv S σ p)):
    actualModifiedH S σ p*histD1 p=actualRegularHsymbol S p*histD1 p:=by
  let H:=actualRegularHsymbol S p
  let K:=actualModifiedHinv S σ p
  have hHdet: IsUnit H.det:=(Matrix.isUnit_iff_isUnit_det _).mp hH
  have hKdet: IsUnit K.det:=(Matrix.isUnit_iff_isUnit_det _).mp hK
  have hKH:K*(H*histD1 p)=histD1 p:=by
    unfold K actualModifiedHinv
    rw [Matrix.add_mul,Matrix.smul_mul]
    have h1:H⁻¹*(H*histD1 p)=histD1 p:=by
      rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul H hHdet,Matrix.one_mul]
    change H⁻¹*(H*histD1 p)+(σ:ℂ) •
      (H⁻¹*histDnextStar 2 p*histDnext 2 p*H⁻¹*(H*histD1 p))=histD1 p
    rw [h1]
    have h0:H⁻¹*histDnextStar 2 p*histDnext 2 p*H⁻¹*(H*histD1 p)=0:=by
      calc
        _=H⁻¹*histDnextStar 2 p*(histDnext 2 p*(H⁻¹*(H*histD1 p))):=by simp only [Matrix.mul_assoc]
        _=0:=by rw [h1,actualHistD2D1Zero432,Matrix.mul_zero]
    rw [h0,smul_zero,add_zero]
  change K⁻¹*histD1 p=H*histD1 p
  calc
    _=K⁻¹*(K*(H*histD1 p)):=congrArg (fun X=>K⁻¹*X) hKH.symm
    _=_:=by rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul K hKdet,Matrix.one_mul]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryUniformJGram432
#print axioms Step17Source.Occupied.HardTwo.actualHistoryModifiedH_d1_432
