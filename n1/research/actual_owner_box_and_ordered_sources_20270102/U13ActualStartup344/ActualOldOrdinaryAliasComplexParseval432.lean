import ActualOldOrdinaryAliasParseval432
/-! Actual complex fine-cell alias transform is real p=0 DFT
followed by the diagonal exp(i p·r/L). The latter has norm
≤exp(4η) on the genuine box. Hence true Parseval row price
on complex strip with an explicit diagonal cost, no complex
conjugate-transpose used there. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1200000

theorem actualOldOrdinaryAliasPhaseComplexFactor432(L:ℕ)(hL:0<L)
    (p:HistMomentum)(l r:HistAlias L):
    actualOldOrdinaryFineAliasPhase432 L p l r=
      Complex.exp (Complex.I*(∑i:Fin 4,p i*(actualHistAliasOffset432 L r i:ℂ))/(L:ℂ))*
      actualOldOrdinaryFineAliasPhase432 L 0 l r:=by
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  have hq(i:Fin 4):histAliasMomentum L p l i=p i/(L:ℂ)+histAliasMomentum L 0 l i:=by
    apply mul_right_cancel₀ hLc
    rw [actualOldAliasScaledMomentumExact432 L hL p l i,add_mul,
      actualOldAliasScaledMomentumExact432 L hL 0 l i]
    simp [hLc]
  unfold actualOldOrdinaryFineAliasPhase432
  simp_rw [hq,add_mul,Finset.sum_add_distrib]
  rw [mul_add,Complex.exp_add]
  congr 2
  rw [mul_div_assoc,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl;intro i _;ring

theorem actualOldOrdinaryAliasComplexDiagonalCap432(L:ℕ)(hL:0<L)(hodd:L%2=1)
    (p:HistMomentum)(r:HistAlias L)(η:ℝ)(hη:0≤η)(hy:∀i,|(p i).im|≤η):
    ‖Complex.exp (Complex.I*(∑i:Fin 4,p i*(actualHistAliasOffset432 L r i:ℂ))/(L:ℂ))‖≤Real.exp (4*η):=by
  have he:Complex.exp (Complex.I*(∑i:Fin 4,p i*(actualHistAliasOffset432 L r i:ℂ))/(L:ℂ))=
      actualOldOrdinaryFineAliasPhase432 L p (histPrincipalAlias L hL) r:=by
    unfold actualOldOrdinaryFineAliasPhase432
    rw [histAliasPrincipalMomentum]
    unfold histScale
    congr 1
    rw [mul_div_assoc,Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl;intro i _;ring
  rw [he]
  exact actualOldOrdinaryAliasPhaseCap432 L hL hodd p (histPrincipalAlias L hL) r η hη hy

theorem actualOldOrdinaryAliasComplexParseval432(L:ℕ)(hL:0<L)(hodd:L%2=1)
    (p:HistMomentum)(F:HistAlias L→ℂ)(η:ℝ)(hη:0≤η)(hy:∀i,|(p i).im|≤η):
    ∑r:HistAlias L,‖actualOldOrdinaryAliasInverse432 L p F r‖^2≤
      Real.exp (8*η)*(∑l:HistAlias L,‖F l‖^2):=by
  let A:=fun r:HistAlias L=>Complex.exp (Complex.I*(∑i:Fin 4,p i*(actualHistAliasOffset432 L r i:ℂ))/(L:ℂ))
  have he(r:HistAlias L):actualOldOrdinaryAliasInverse432 L p F r=A r*actualOldOrdinaryAliasInverse432 L 0 F r:=by
    unfold actualOldOrdinaryAliasInverse432
    simp_rw [actualOldOrdinaryAliasPhaseComplexFactor432 L hL p, mul_assoc,←Finset.mul_sum]
    change A r*_/((L:ℂ)^2)=A r*(_/(L:ℂ)^2)
    ring
  calc
    _≤∑r:HistAlias L,Real.exp (8*η)*‖actualOldOrdinaryAliasInverse432 L 0 F r‖^2:=by
      apply Finset.sum_le_sum;intro r _
      rw [he,norm_mul,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hA:=actualOldOrdinaryAliasComplexDiagonalCap432 L hL hodd p r η hη hy
      calc
        _≤(Real.exp (4*η))^2:=pow_le_pow_left₀ (norm_nonneg _) hA 2
        _=_:=by rw [pow_two,←Real.exp_add];congr 1;ring
    _=_:=by
      rw [←Finset.mul_sum,actualOldOrdinaryAliasRealParseval432 L hL 0 (fun i=>by simp) F]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasPhaseComplexFactor432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasComplexDiagonalCap432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasComplexParseval432
