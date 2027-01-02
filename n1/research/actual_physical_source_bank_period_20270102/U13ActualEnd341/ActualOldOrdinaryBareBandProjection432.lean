import ActualOldOrdinaryVariableBandGraphBlocks432
/-! Exact bare width-one regular projection equals normalized
literal Hermitian Wilson momentum symbol, with original
Paper gamma and mass −1. At p=0 this is regular and equals
Pminus. This is momentum identity, NOT equality of the curved
translated-cut grouped sign path bank. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex XuGap.OriginalOccupiedBandBilinearPole851
open scoped Matrix BigOperators
set_option maxHeartbeats 1200000

def actualOldOrdinaryBareWilsonMomentum432(p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  actualOldOrdinaryPaperGammaFive432*
    (actualOldOrdinaryBandKLiteral432 p • (1:Matrix (Fin 4) (Fin 4) ℂ)+
      Complex.I • actualOldOrdinaryPaperGBlock432 (fun i=>Complex.sin (p i)))

theorem actualOldOrdinaryBarePrincipal432(p:HistMomentum):
    actualOldOrdinarySpinPrincipalDLiteral432 [] p=actualOldOrdinaryBandOmegaLiteral432 p+actualOldOrdinaryBandKLiteral432 p ∧
    actualOldOrdinarySpinPrincipalALiteral432 [] p=1 ∧
    actualOldOrdinarySpinPrincipalWLiteral432 [] p=actualOldOrdinaryBandOmegaLiteral432 p-actualOldOrdinaryBandKLiteral432 p ∧
    actualOldOrdinarySpinPrincipaldLiteral432 [] p=(fun i=>Complex.sin (p i)) ∧
    actualOldOrdinarySpinNonprincipalLiteral432 [] p=0:=by
  have hs:histScale 1 p=p:=by funext i;simp [histScale]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [actualOldOrdinarySpinPrincipalDLiteral432,actualOldOrdinarySpinWidthLiteral432,hs]
  · simp [actualOldOrdinarySpinPrincipalALiteral432,actualOldOrdinarySpinFilterLiteral432]
  · simp [actualOldOrdinarySpinPrincipalWLiteral432,actualOldOrdinarySpinWidthLiteral432,hs]
  · funext i
    simp [actualOldOrdinarySpinPrincipaldLiteral432,actualOldOrdinarySpinWidthLiteral432,hs]
  · funext i
    unfold actualOldOrdinarySpinNonprincipalLiteral432
    change (∑r∈Finset.univ.erase (histPrincipalAlias (actualOldOrdinarySpinWidthLiteral432 []) (actualOldOrdinarySpinWidthPos432 [])),_)=0
    apply Finset.sum_eq_zero
    intro r hr
    exfalso
    apply (Finset.mem_erase.mp hr).1
    funext j
    apply Fin.ext
    have hh:(r j).val<1:=(r j).isLt
    change (r j).val=0
    omega

theorem actualOldOrdinaryBareHdenNum432(p:HistMomentum):
    actualOldOrdinaryVariableSpinHden432 [] p=2*actualOldOrdinaryBandOmegaLiteral432 p ∧
    actualOldOrdinaryVariableSpinNum432 [] p=(fun i=>Complex.sin (p i)):=by
  obtain ⟨hD,hA,hW,hd,hu⟩:=actualOldOrdinaryBarePrincipal432 p
  constructor
  · unfold actualOldOrdinaryVariableSpinHden432
    rw [hD,hA,hW,hd,hu]
    simp [denominator,dot]
    ring
  · unfold actualOldOrdinaryVariableSpinNum432
    funext i
    rw [hD,hA,hd,hu]
    simp [numerator]

theorem actualOldOrdinaryBareBandProjection432(p:HistMomentum)
    (hΩ:actualOldOrdinaryBandOmegaLiteral432 p≠0):
    actualOldOrdinaryVariableSpinProjectionLiteral432 [] p=
      (1/2:ℂ) • ((1:Matrix (Fin 4) (Fin 4) ℂ)+
        (actualOldOrdinaryBandOmegaLiteral432 p)⁻¹ • actualOldOrdinaryBareWilsonMomentum432 p):=by
  obtain ⟨hD,_,_,_,_⟩:=actualOldOrdinaryBarePrincipal432 p
  obtain ⟨hH,hN⟩:=actualOldOrdinaryBareHdenNum432 p
  unfold actualOldOrdinaryVariableSpinProjectionLiteral432 actualOldOrdinaryPaperBandProjection432
  rw [hD,hH,hN]
  have hscalar:2*((actualOldOrdinaryBandOmegaLiteral432 p+actualOldOrdinaryBandKLiteral432 p)/
      (2*actualOldOrdinaryBandOmegaLiteral432 p))-1=
      (actualOldOrdinaryBandOmegaLiteral432 p)⁻¹*actualOldOrdinaryBandKLiteral432 p:=by
    field_simp [hΩ]
    ring
  rw [hscalar]
  unfold actualOldOrdinaryBareWilsonMomentum432
  rw [←Matrix.mul_smul]
  congr 2
  rw [smul_add,smul_smul,smul_smul]
  congr 1
  unfold actualOldOrdinaryPaperGBlock432
  simp only [Finset.smul_sum,smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  field_simp [hΩ]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryBarePrincipal432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryBareHdenNum432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryBareBandProjection432
