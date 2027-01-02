import ActualOldOrdinaryVariableBandAnalyticFromCone432
/-! Actual original regular D/H and Num/H chart. Derivatives of
both literal numerators are supplied by the same original pole-free
nonprincipal microlocal sums and the principal sqrt slit. No principal
D inverse and no separately supplied Gram inverse. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex XuGap.OriginalOccupiedBandBilinearPole851
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryNumeratorsAnalyticFromCone432(steps:List ActualOrdinaryHistoryStep)
    (hodd:actualOldOrdinarySpinWidthLiteral432 steps%2=1)
    (p:HistMomentum)(η:ℝ)(hη:0≤η)(hη1:4*η≤1/10000)
    (hηκ:16*η≤actualOldOrdinaryWilsonConeκ432*Real.pi)
    (hx:∀j,|(p j).re|≤3*Real.pi/2)(hy:∀j,|(p j).im|≤η):
    DifferentiableAt ℂ (actualOldOrdinarySpinPrincipalDLiteral432 steps) p ∧
      ∀i,DifferentiableAt ℂ (fun x=>actualOldOrdinaryVariableSpinNum432 steps x i) p:=by
  classical
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  have hM:0<M:=actualOldOrdinarySpinWidthPos432 steps
  let c:=histPrincipalAlias M hM
  have hz(r:HistAlias M):actualOldOrdinaryWilsonZLiteral432 (histAliasMomentum M p r)∈Complex.slitPlane:=
    actualOldOrdinaryWilsonSqrtSlitFromAlias432 M hM hodd p r η hη hη1 hx hy
  have hz0:=hz c
  change actualOldOrdinaryWilsonZLiteral432 (histAliasMomentum M p (histPrincipalAlias M hM))∈Complex.slitPlane at hz0
  rw [histAliasPrincipalMomentum M hM p] at hz0
  have hN:∀r∈Finset.univ.erase c,
      let q:=histAliasMomentum M p r
      actualOldOrdinaryBandOmegaLiteral432 q+actualOldOrdinaryBandKLiteral432 q≠0:=by
    intro r hr
    obtain ⟨i,hi⟩:=actualOldOrdinaryAliasNonprincipalAxis432 M hM r (Finset.mem_erase.mp hr).1
    exact actualOldOrdinaryWilsonNonprincipalAliasDenNonzero432 M hM hodd p r i η hη
      (hη1.trans (by norm_num)) hηκ hx hy hi
  have hu(i:Fin 4):DifferentiableAt ℂ (fun x=>actualOldOrdinarySpinNonprincipalLiteral432 steps x i) p:=
    actualOldOrdinaryNonprincipalDifferentiableAt432 steps p i
      (fun r _=>by simpa only [actualOldOrdinaryWilsonZLiteral432] using hz r) hN
  let q:=histScale M
  have hq:Differentiable ℂ q:=actualOldOrdinaryScaleDifferentiable432 M
  have hO:DifferentiableAt ℂ (fun x=>actualOldOrdinaryBandOmegaLiteral432 (q x)) p:=
    (actualOldOrdinaryWilsonOmegaDifferentiableAt432 (q p) hz0).comp p hq.differentiableAt
  have hK:DifferentiableAt ℂ (fun x=>actualOldOrdinaryBandKLiteral432 (q x)) p:=
    actualOldOrdinaryWilsonKDifferentiable432.differentiableAt.comp p hq.differentiableAt
  have hF:DifferentiableAt ℂ (fun x=>actualOldOrdinarySpinFilterLiteral432 steps (q x)) p:=
    (actualOldOrdinaryFilterDifferentiable432 steps).differentiableAt.comp p hq.differentiableAt
  have hD:DifferentiableAt ℂ (actualOldOrdinarySpinPrincipalDLiteral432 steps) p:=
    (differentiableAt_const _).mul (hO.add hK)
  have hA:DifferentiableAt ℂ (actualOldOrdinarySpinPrincipalALiteral432 steps) p:=hF.pow 2
  have hd(i:Fin 4):DifferentiableAt ℂ (fun x=>actualOldOrdinarySpinPrincipaldLiteral432 steps x i) p:=by
    unfold actualOldOrdinarySpinPrincipaldLiteral432
    change DifferentiableAt ℂ (fun x=> (M:ℂ)*Complex.sin (q x i)) p
    fun_prop
  refine ⟨hD,?_⟩
  intro i
  unfold actualOldOrdinaryVariableSpinNum432 numerator
  exact (hD.mul (hu i)).add (hA.mul (hd i))

theorem actualOldOrdinaryProjectionCoordinatesAnalytic432(steps:List ActualOrdinaryHistoryStep)
    (hodd:actualOldOrdinarySpinWidthLiteral432 steps%2=1)
    (p:HistMomentum)(η:ℝ)(hη:0≤η)(hη1:4*η≤1/10000)
    (hηκ:16*η≤actualOldOrdinaryWilsonConeκ432*Real.pi)
    (hx:∀j,|(p j).re|≤3*Real.pi/2)(hy:∀j,|(p j).im|≤η)
    (hH:actualOldOrdinaryVariableSpinHden432 steps p≠0)(i j:Fin 4):
    DifferentiableAt ℂ (fun x=>actualOldOrdinaryVariableSpinProjectionLiteral432 steps x i j) p:=by
  have hHder:=actualOldOrdinaryVariableHdenAnalyticFromCone432 steps hodd p η hη hη1 hηκ hx hy
  have hinv:=hHder.inv hH
  have hN:=actualOldOrdinaryNumeratorsAnalyticFromCone432 steps hodd p η hη hη1 hηκ hx hy
  let f:=fun x:HistMomentum=>actualOldOrdinarySpinPrincipalDLiteral432 steps x/actualOldOrdinaryVariableSpinHden432 steps x
  let w:=fun (x:HistMomentum) (k:Fin 4)=>actualOldOrdinaryVariableSpinNum432 steps x k/actualOldOrdinaryVariableSpinHden432 steps x
  have hf:DifferentiableAt ℂ f p:=by
    have hh:DifferentiableAt ℂ (fun x:HistMomentum=>actualOldOrdinarySpinPrincipalDLiteral432 steps x*(actualOldOrdinaryVariableSpinHden432 steps x)⁻¹) p:=hN.1.mul hinv
    simpa only [f,div_eq_mul_inv] using hh
  have hw(k:Fin 4):DifferentiableAt ℂ (fun x=>w x k) p:=by
    have hh:DifferentiableAt ℂ (fun x:HistMomentum=>actualOldOrdinaryVariableSpinNum432 steps x k*(actualOldOrdinaryVariableSpinHden432 steps x)⁻¹) p:=(hN.2 k).mul hinv
    simpa only [w,div_eq_mul_inv] using hh
  change DifferentiableAt ℂ (fun x=>actualOldOrdinaryPaperBandProjection432 (f x) (w x) i j) p
  unfold actualOldOrdinaryPaperBandProjection432 actualOldOrdinaryPaperGBlock432
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.sum_apply,smul_eq_mul]
  fun_prop
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryNumeratorsAnalyticFromCone432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryProjectionCoordinatesAnalytic432
