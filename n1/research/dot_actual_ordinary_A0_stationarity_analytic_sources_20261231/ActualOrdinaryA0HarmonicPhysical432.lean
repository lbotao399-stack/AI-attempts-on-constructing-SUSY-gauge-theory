import ActualOrdinaryA0RegularPhysicalStationaryRows432
import ActualOrdinaryAliasRootZero432

/-! No meromorphic division at harmonic: exact actual principal
column L^-1 I, actual nonprincipal J-fold box zero, and native
d1(0)=0. This completes the Fourier row identity at p=0. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualHistCurvatureKZero432 (S:ActualDiagonalPoleSplit):
    actualHistCurvatureK432 S 0=0:=by
  simp [actualHistCurvatureK432,histD1_zero]

theorem actualRegularA0HarmonicPhysical432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hJ:0<step.J)(h:PoleNormalizedAtZero S):
    let O:=actualOrdinaryPoleStep S step
    (∀l:HistAlias step.L,∀i j:Fin 4,
      let k:=histAliasMomentum step.L 0 l
      (step.L:ℂ)^4*(∑r:Fin 4,actualHistCurvatureK432 S k i r*
        actualRegularA0Alias S step 0 l r j)=
      histFilterStar step.L step.J k i*actualHistCurvatureK432 O 0 i j) ∧
    (∀i j:Fin 4,
      (∑l:HistAlias step.L,histFilter step.L step.J (histAliasMomentum step.L 0 l) i*
        actualRegularA0Alias S step 0 l i j)=
      (if i=j then 1 else 0)-(step.κ:ℂ)⁻¹*actualHistCurvatureK432 O 0 i j) ∧
    (∀j:Fin 4,(∑i:Fin 4,histQstar 0 i*
      actualHistCurvatureK432 O 0 i j)=0):=by
  classical
  dsimp only
  have hscale:histScale step.L 0=0:=by funext i; simp [histScale]
  let l0:=histPrincipalAlias step.L step.hL
  have halias:histAliasMomentum step.L 0 l0=0:=
    (histAliasPrincipalMomentum step.L step.hL 0).trans hscale
  have hP:actualRegularA0Alias S step 0 l0=
      (1/(step.L:ℂ)) • (1:Matrix (Fin 4) (Fin 4) ℂ):=by
    unfold actualRegularA0Alias
    rw [if_pos rfl]
    exact actualA0PrincipalAtZero S step h
  have hN (l:HistAlias step.L)(hl:l≠l0):actualRegularA0Alias S step 0 l=0:=by
    unfold actualRegularA0Alias
    rw [if_neg hl]
    exact (actualNonprincipalHarmonicZero_fromLiteralBox S step hJ l hl).1
  have hK:=actualHistCurvatureKZero432 (actualOrdinaryPoleStep S step)
  have hf (i:Fin 4):histFilter step.L step.J (histAliasMomentum step.L 0 l0) i=(step.L:ℂ):=by
    rw [halias]
    simp [histFilter,histBox_zero step.L step.hL,histLine_zero]
  refine ⟨?_,?_,?_⟩
  · intro l i j
    rw [hK]
    by_cases hl:l=l0
    · subst l
      rw [halias,actualHistCurvatureKZero432]
      simp
    · rw [hN l hl]
      simp
  · intro i j
    rw [hK]
    have hsum:(∑l:HistAlias step.L,histFilter step.L step.J (histAliasMomentum step.L 0 l) i*
        actualRegularA0Alias S step 0 l i j)=
      histFilter step.L step.J (histAliasMomentum step.L 0 l0) i*
        actualRegularA0Alias S step 0 l0 i j:=by
      apply Finset.sum_eq_single l0
      · intro l _ hl
        rw [hN l hl]
        simp
      · simp
    rw [hsum,hf,hP]
    have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
    by_cases hij:i=j <;> simp [Matrix.one_apply,hij,hL]
  · intro j
    rw [hK]
    simp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualRegularA0HarmonicPhysical432
