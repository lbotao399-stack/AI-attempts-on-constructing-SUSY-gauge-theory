import ActualOldOrdinaryAliasComplexParseval432
import ActualOldOrdinaryEndAliasSymbolCore432
/-! True physical 4 L⁴ residue-spin cell L² envelope from
squared actual alias mass. Valid m≥1 unlike absolute alias sum,
and actual one-step fine difference is the same alias Q multiplier. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1200000

theorem actualOldOrdinaryAliasCellL2Envelope432(L m:ℕ)(hL:0<L)(hodd:L%2=1)(hm:1≤m)
    (p:HistMomentum)(F:HistAlias L→Fin 4→ℂ)(w A:ℝ)(hw:0≤w)(hA:0≤A)(hy:∀i,|(p i).im|≤w)
    (hF:∀l k,‖F l k‖≤A*actualHistAliasWeight432 L m l):
    Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,
      ‖actualOldOrdinaryAliasInverse432 L p (fun l=>F l r.2) r.1‖^2)≤
      2*Real.exp (4*w)*A*Real.sqrt ((∑' z:ℤ,actualHistIntegerWeight432 z)^4):=by
  let S:ℝ:=(∑' z:ℤ,actualHistIntegerWeight432 z)^4
  have hS:0≤S:=by dsimp [S];positivity
  have hh(k:Fin 4):∑r:HistAlias L,‖actualOldOrdinaryAliasInverse432 L p (fun l=>F l k) r‖^2≤
      Real.exp (8*w)*A^2*S:=by
    apply (actualOldOrdinaryAliasComplexParseval432 L hL hodd p (fun l=>F l k) w hw hy).trans
    have hs:(∑l:HistAlias L,‖F l k‖^2)≤A^2*S:=by
      calc
        _≤∑l:HistAlias L,(A*actualHistAliasWeight432 L m l)^2:=
          Finset.sum_le_sum fun l _=>pow_le_pow_left₀ (norm_nonneg _) (hF l k) 2
        _=A^2*∑l:HistAlias L,actualHistAliasWeight432 L m l^2:=by
          simp_rw [mul_pow,←Finset.mul_sum]
        _≤_:=mul_le_mul_of_nonneg_left (actualHistAliasWeightMass432 L m hm) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans_eq (by ring)
  have hsum:(∑r:ActualOldOrdinaryFineCell432 L,‖actualOldOrdinaryAliasInverse432 L p
      (fun l=>F l r.2) r.1‖^2)≤4*(Real.exp (8*w)*A^2*S):=by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    calc
      _≤∑k:Fin 4,Real.exp (8*w)*A^2*S:=Finset.sum_le_sum fun k _=>hh k
      _=_:=by simp [nsmul_eq_mul]
  apply (Real.sqrt_le_sqrt hsum).trans
  apply le_of_eq
  have hexp:(Real.exp (4*w))^2=Real.exp (8*w):=by
    rw [pow_two,←Real.exp_add]
    congr 1;ring
  have hsq:(2*Real.exp (4*w)*A*Real.sqrt S)^2=4*(Real.exp (8*w)*A^2*S):=by
    simp only [mul_pow,Real.sq_sqrt hS,hexp]
    ring
  rw [←hsq,Real.sqrt_sq (by positivity)]

theorem actualOldOrdinaryEndDifferenceAliasExact432(L:ℕ)(hL:0<L)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(p:HistMomentum)(r:ActualOldOrdinaryFineCell432 L)(μ:Fin 4):
    actualOldOrdinaryEndAliasDifferenceSymbol432 L hL F r μ p=
      actualOldOrdinaryAliasInverse432 L p (fun l=>F p l r.2*histQ (histAliasMomentum L p l) μ) r.1:=by
  unfold actualOldOrdinaryEndAliasDifferenceSymbol432 actualOldOrdinaryEndAliasSymbol432
  rw [actualOldOrdinaryAliasInverseDiffExact432 L hL p (fun l=>F p l r.2) r.1 μ]
  unfold actualOldOrdinaryAliasInverse432
  congr 1
  apply Finset.sum_congr rfl;intro l _
  ring

theorem actualOldOrdinaryEndAliasL2OnBox432(L m:ℕ)(hL:0<L)(hodd:L%2=1)(hm:1≤m)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(p:HistMomentum)(w D R:ℝ)(hw:0≤w)
    (hD:0≤D)(hR:0≤R)(hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤w)
    (hF:∀l k,‖F p l k‖≤D*Real.sqrt L*actualHistAliasWeight432 L m l)
    (hMoment:∀l k μ,(1+|actualHistAliasRealOffset432 L l μ|)*‖F p l k‖≤R*Real.sqrt L*actualHistAliasWeight432 L m l)
    (μ:Fin 4):
    let S:ℝ:=(∑' z:ℤ,actualHistIntegerWeight432 z)^4
    let M:ℝ:=(2+Real.exp w)*(3*Real.pi/2+w+2*Real.pi)
    Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,‖actualOldOrdinaryEndAliasSymbol432 L F r p‖^2)≤
      2*Real.exp (4*w)*D*Real.sqrt S*Real.sqrt L ∧
    Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,‖actualOldOrdinaryEndAliasDifferenceSymbol432 L hL F r μ p‖^2)≤
      2*Real.exp (4*w)*M*R*Real.sqrt S/Real.sqrt L:=by
  let S:ℝ:=(∑' z:ℤ,actualHistIntegerWeight432 z)^4
  let M:ℝ:=(2+Real.exp w)*(3*Real.pi/2+w+2*Real.pi)
  have hM:0≤M:=by dsimp [M];positivity
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hs:0<Real.sqrt (L:ℝ):=Real.sqrt_pos.2 hLr
  constructor
  · have hh:=actualOldOrdinaryAliasCellL2Envelope432 L m hL hodd hm p (F p) w (D*Real.sqrt L)
        hw (by positivity) hy hF
    change Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,‖actualOldOrdinaryAliasInverse432 L p
      (fun l=>F p l r.2) r.1‖^2)≤_
    exact hh.trans_eq (by ring)
  · let G:=fun l k=>F p l k*histQ (histAliasMomentum L p l) μ
    have hG(l:HistAlias L)(k:Fin 4):‖G l k‖≤(M*R/Real.sqrt L)*actualHistAliasWeight432 L m l:=by
      let d:=1+|actualHistAliasRealOffset432 L l μ|
      have hQ:‖histQ (histAliasMomentum L p l) μ‖≤M*d/(L:ℝ):=
        actualOldOrdinaryAliasForwardDiffCap432 L hL p l μ w hw (hx μ) (hy μ)
      have hh:=mul_le_mul_of_nonneg_left (hMoment l k μ) (show 0≤M/(L:ℝ) by positivity)
      unfold G
      rw [norm_mul]
      calc
        _≤‖F p l k‖*(M*d/(L:ℝ)):=mul_le_mul_of_nonneg_left hQ (norm_nonneg _)
        _=(M/(L:ℝ))*(d*‖F p l k‖):=by ring
        _≤_:=le_trans hh (le_of_eq (by
          field_simp [hLr.ne',hs.ne']
          rw [Real.sq_sqrt hLr.le]
          ring))
    have hh:=actualOldOrdinaryAliasCellL2Envelope432 L m hL hodd hm p G w (M*R/Real.sqrt L) hw (by positivity) hy hG
    simp_rw [actualOldOrdinaryEndDifferenceAliasExact432 L hL F p _ μ]
    change Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,‖actualOldOrdinaryAliasInverse432 L p (fun l=>G l r.2) r.1‖^2)≤_
    exact hh.trans_eq (by ring)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasCellL2Envelope432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryEndDifferenceAliasExact432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryEndAliasL2OnBox432
