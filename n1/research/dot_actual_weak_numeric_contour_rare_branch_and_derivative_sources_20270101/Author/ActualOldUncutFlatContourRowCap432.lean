import ActualOldRegisteredWeakPhysicalRowColumn432

/-! Exact full uncut flat physical absolute row caps from the same
actual exponential Fourier bank. All integer lifts retained,
one native endpoint per lift; no volume dependence. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldUncutFlatSameLevelEntryAbs432{A D:Type}(sym:FlatSymbol A D)
    (x y:Site N.val)(a:A)(b:D)(ca cb:Fin 3)
    (hAbs:Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient sym z a b|)):
    |actualOldUncutFlatCanonical432 sym x y a b ca cb|≤
      ∑'z:LiftVector,if endSigned x (canonicalRoute z)=y then
        |actualPhysicalFourierCoefficient sym z a b| else 0:=by
  classical
  let f:=fun z:LiftVector=>if endSigned x (canonicalRoute z)=y then
    actualPhysicalFourierCoefficient sym z a b*(if ca=cb then 1 else 0) else 0
  let g:=fun z:LiftVector=>if endSigned x (canonicalRoute z)=y then
    |actualPhysicalFourierCoefficient sym z a b| else 0
  have hf:Summable f:=by
    apply Summable.of_norm_bounded hAbs
    intro z
    by_cases hz:endSigned x (canonicalRoute z)=y <;> by_cases hc:ca=cb <;>
      simp [f,hz,hc,Real.norm_eq_abs]
  have hg:Summable g:=by
    apply Summable.of_norm_bounded hAbs
    intro z
    by_cases hz:endSigned x (canonicalRoute z)=y <;> simp [g,hz,Real.norm_eq_abs]
  change |∑'z,f z|≤∑'z,g z
  refine (norm_tsum_le_tsum_norm hf).trans ?_
  apply tsum_le_tsum _ hf.norm hg
  intro z
  by_cases hz:endSigned x (canonicalRoute z)=y <;> by_cases hc:ca=cb <;>
    simp [f,g,hz,hc,Real.norm_eq_abs]

theorem actualOldUncutFlatSameLevelRowCap432{A D:Type}[Fintype D](sym:FlatSymbol A D)
    (η K:ℝ)(hη:0<η)(hK:0≤K)
    (hc:∀z a b,|actualPhysicalFourierCoefficient sym z a b|≤K*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (x:Site N.val)(a:A)(ca:Fin 3):
    ∑y:Site N.val,∑b:D,∑cb:Fin 3,|actualOldUncutFlatCanonical432 sym x y a b ca cb|≤
      3*(Fintype.card D:ℝ)*K*actualOldGeometricRootCap432 η:=by
  classical
  have hAbs:=actualOldContourAbsoluteSummable432 sym η K hη hK hc
  calc
    _≤∑y:Site N.val,∑b:D,∑cb:Fin 3,∑'z:LiftVector,if endSigned x (canonicalRoute z)=y then
      |actualPhysicalFourierCoefficient sym z a b| else 0:=Finset.sum_le_sum
      (fun y _=>Finset.sum_le_sum (fun b _=>Finset.sum_le_sum (fun cb _=>
        actualOldUncutFlatSameLevelEntryAbs432 sym x y a b ca cb (hAbs a b))))
    _=3*(∑b:D,∑'z:LiftVector,|actualPhysicalFourierCoefficient sym z a b|):=by
      simp_rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
      rw [Finset.sum_comm,←Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      rw [←tsum_sum (fun y _=>by
        apply Summable.of_norm_bounded (hAbs a b)
        intro z
        by_cases hz:endSigned x (canonicalRoute z)=y <;> simp [hz,Real.norm_eq_abs])]
      congr 1
      funext z
      simp
    _≤_:=by
      have hExp:=actualOldFullLiftGeom432 η hη
      simp_rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _≤∑b:D,K*actualOldGeometricRootCap432 η:=Finset.sum_le_sum (fun b _=>by
          calc
            _≤∑'z:LiftVector,K*Real.exp (-η*((canonicalRoute z).length:ℝ)):=
              tsum_le_tsum (fun z=>hc z a b) (hAbs a b) (hExp.1.mul_left K)
            _=K*(∑'z:LiftVector,Real.exp (-η*((canonicalRoute z).length:ℝ))):=tsum_mul_left
            _≤_:=mul_le_mul_of_nonneg_left hExp.2 hK)
        _=_:=by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc]

variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)

theorem actualOldUncutFlatMixedRowCap432(η K:ℝ)(hη:0<η)(hK:0≤K)
    (hc:∀r z a b,actualOldMixedCoeffWeight432 S step row r z a b≤
      K/(step.L:ℝ)^2*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (x:Site N.val)(a:HistDoubledTwo)(ca:Fin 3):
    ∑y:Site M.val,∑b:HistDoubledTwo,∑cb:Fin 3,|actualOldUncutFlatMf432 S step row x y a b ca cb|≤
      3*(Fintype.card HistDoubledTwo:ℝ)*(K/(step.L:ℝ)^2)*actualOldGeometricRootCap432 η:=by
  classical
  let r:=registeredResidue step.L step.hL x
  let sym:=restrictActualRealMomentum (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L r))
  let wt:=fun z:LiftVector=>fun b:HistDoubledTwo=>|actualPhysicalFourierCoefficient sym z a b|
  have hAbs:=actualOldContourAbsoluteSummable432 sym η (K/(step.L:ℝ)^2) hη (by positivity) (hc r)
  have hentry(y:Site M.val)(b:HistDoubledTwo)(cb:Fin 3):
      |actualOldUncutFlatMf432 S step row x y a b ca cb|≤∑'z:LiftVector,
        if registeredCellHit (nativeCenteredParent step.L x) z y then wt z b else 0:=by
    unfold actualOldUncutFlatMf432
    let f:=fun z:LiftVector=>if registeredCellHit (nativeCenteredParent step.L x) z y then
      actualPhysicalFourierCoefficient sym z a b*(if ca=cb then 1 else 0) else 0
    let g:=fun z:LiftVector=>if registeredCellHit (nativeCenteredParent step.L x) z y then wt z b else 0
    have hf:Summable f:=by
      apply Summable.of_norm_bounded (hAbs a b)
      intro z
      by_cases hz:registeredCellHit (nativeCenteredParent step.L x) z y <;> by_cases hc:ca=cb <;>
        simp [f,hz,hc,Real.norm_eq_abs]
    have hg:Summable g:=by
      apply Summable.of_norm_bounded (hAbs a b)
      intro z
      by_cases hz:registeredCellHit (nativeCenteredParent step.L x) z y <;> simp [g,wt,hz,Real.norm_eq_abs]
    change |∑'z,f z|≤∑'z,g z
    refine (norm_tsum_le_tsum_norm hf).trans ?_
    apply tsum_le_tsum _ hf.norm hg
    intro z
    by_cases hz:registeredCellHit (nativeCenteredParent step.L x) z y <;> by_cases hc:ca=cb <;>
      simp [f,g,wt,hz,hc,Real.norm_eq_abs]
  calc
    _≤∑y:Site M.val,∑b:HistDoubledTwo,∑cb:Fin 3,∑'z:LiftVector,
      if registeredCellHit (nativeCenteredParent step.L x) z y then wt z b else 0:=
      Finset.sum_le_sum (fun y _=>Finset.sum_le_sum (fun b _=>Finset.sum_le_sum (fun cb _=>hentry y b cb)))
    _=3*(∑b:HistDoubledTwo,∑'z:LiftVector,wt z b):=by
      simp_rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
      rw [Finset.sum_comm,←Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      rw [←tsum_sum (fun y _=>by
        apply Summable.of_norm_bounded (hAbs a b)
        intro z
        by_cases hz:registeredCellHit (nativeCenteredParent step.L x) z y <;> simp [wt,hz,Real.norm_eq_abs])]
      congr 1
      funext z
      simp_rw [actualOldMixedCellHitUniqueEq432]
      simp
    _≤_:=by
      have hExp:=actualOldFullLiftGeom432 η hη
      simp_rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _≤∑b:HistDoubledTwo,K/(step.L:ℝ)^2*actualOldGeometricRootCap432 η:=
          Finset.sum_le_sum (fun b _=>by
            calc
              _≤∑'z:LiftVector,K/(step.L:ℝ)^2*Real.exp (-η*((canonicalRoute z).length:ℝ)):=
                tsum_le_tsum (fun z=>hc r z a b) (hAbs a b) (hExp.1.mul_left _)
              _≤_:=by rw [tsum_mul_left];exact mul_le_mul_of_nonneg_left hExp.2 (by positivity))
        _=_:=by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc]

end
end Step17Source.Occupied.Marked
