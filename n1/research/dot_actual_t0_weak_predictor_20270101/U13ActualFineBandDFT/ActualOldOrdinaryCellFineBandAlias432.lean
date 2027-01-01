import ActualOldOrdinaryAliasCellDFT432
/-! Literal original variable-history fine band kernel formula:
∑alias exp(iq·(r−s)) P_l/(L^4). Exact DFT block diagonalization
for any actual chosen alias bank P_l, hence in particular original
actualHistoryBandProjection tail q. Source-specific variable-history
matrix reentry remains to be checked, not independent P fitting. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000

def actualOldOrdinaryCellFineBandLiteral432(L:ℕ)(p:HistMomentum)(P:HistAlias L→Matrix (Fin 4) (Fin 4) ℂ):
    Matrix (ActualOldOrdinarySpinCellDFTIndex432 L) (ActualOldOrdinarySpinCellDFTIndex432 L) ℂ:=
  fun a b=>(∑l:HistAlias L,Complex.exp (Complex.I*∑i:Fin 4,histAliasMomentum L p l i*
    ((actualHistAliasOffset432 L a.1 i-actualHistAliasOffset432 L b.1 i:ℤ):ℂ))*P l a.2 b.2)/(L:ℂ)^4

def actualOldOrdinaryCellAliasBandDiagonal432(L:ℕ)(P:HistAlias L→Matrix (Fin 4) (Fin 4) ℂ):
    Matrix (ActualOldOrdinarySpinCellDFTIndex432 L) (ActualOldOrdinarySpinCellDFTIndex432 L) ℂ:=
  fun a b=>if a.1=b.1 then P a.1 a.2 b.2 else 0

theorem actualOldOrdinaryCellFineBandAlias432(L:ℕ)(hL:0<L)(p:HistMomentum)
    (P:HistAlias L→Matrix (Fin 4) (Fin 4) ℂ):
    actualOldOrdinaryCellFineBandLiteral432 L p P=
      actualOldOrdinarySpinCellDFT432 L p*actualOldOrdinaryCellAliasBandDiagonal432 L P*
        actualOldOrdinarySpinCellIDFT432 L p:=by
  classical
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  have hleft(a b:ActualOldOrdinarySpinCellDFTIndex432 L):
      (actualOldOrdinarySpinCellDFT432 L p*actualOldOrdinaryCellAliasBandDiagonal432 L P) a b=
        actualOldOrdinaryCellDFT432 L p a.1 b.1*P b.1 a.2 b.2:=by
    simp only [Matrix.mul_apply,actualOldOrdinarySpinCellDFT432,
      actualOldOrdinaryCellAliasBandDiagonal432,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b.1]
    · simp only [if_pos rfl]
      rw [Finset.sum_eq_single a.2]
      · simp
      · intro s _ hs;simp [Ne.symm hs]
      · simp
    · intro l _ hl;simp [hl]
    · simp
  have hr(a b:ActualOldOrdinarySpinCellDFTIndex432 L)(l:HistAlias L):
      (∑s:Fin 4,(actualOldOrdinaryCellDFT432 L p a.1 l*P l a.2 s)*
        (if s=b.2 then actualOldOrdinaryCellIDFT432 L p l b.1 else 0))=
      actualOldOrdinaryCellDFT432 L p a.1 l*P l a.2 b.2*actualOldOrdinaryCellIDFT432 L p l b.1:=by
    rw [Finset.sum_eq_single b.2]
    · simp
    · intro s _ hs;simp [hs]
    · simp
  ext a b
  change (∑l:HistAlias L,Complex.exp (Complex.I*∑i:Fin 4,histAliasMomentum L p l i*
    ((actualHistAliasOffset432 L a.1 i-actualHistAliasOffset432 L b.1 i:ℤ):ℂ))*P l a.2 b.2)/(L:ℂ)^4=
      ∑q:ActualOldOrdinarySpinCellDFTIndex432 L,(actualOldOrdinarySpinCellDFT432 L p*actualOldOrdinaryCellAliasBandDiagonal432 L P) a q*
        actualOldOrdinarySpinCellIDFT432 L p q b
  rw [Fintype.sum_prod_type]
  simp_rw [hleft]
  simp only [actualOldOrdinarySpinCellIDFT432]
  simp_rw [hr]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl;intro l _
  unfold actualOldOrdinaryCellDFT432 actualOldOrdinaryCellIDFT432
  rw [←actualOldOrdinaryAliasPhaseExisting432 L p l a.1,
    ←actualOldOrdinaryAliasPhaseExisting432 L p l b.1]
  unfold actualOldOrdinaryFineAliasPhase432
  rw [←Complex.exp_neg]
  have he:Complex.exp (Complex.I*∑i:Fin 4,histAliasMomentum L p l i*
    ((actualHistAliasOffset432 L a.1 i-actualHistAliasOffset432 L b.1 i:ℤ):ℂ))=
    Complex.exp (Complex.I*∑i:Fin 4,histAliasMomentum L p l i*
      (actualHistAliasOffset432 L a.1 i:ℂ))*
    Complex.exp (-(Complex.I*∑i:Fin 4,histAliasMomentum L p l i*
      (actualHistAliasOffset432 L b.1 i:ℂ))) :=by
    rw [←Complex.exp_add]
    congr 1
    push_cast
    simp only [mul_sub,Finset.sum_sub_distrib]
    ring
  rw [he]
  field_simp [hLc] <;> ring

theorem actualOldOrdinaryCellFineBandDiagonalized432(L:ℕ)(hL:0<L)(p:HistMomentum)
    (P:HistAlias L→Matrix (Fin 4) (Fin 4) ℂ):
    actualOldOrdinarySpinCellIDFT432 L p*actualOldOrdinaryCellFineBandLiteral432 L p P*
      actualOldOrdinarySpinCellDFT432 L p=actualOldOrdinaryCellAliasBandDiagonal432 L P:=by
  rw [actualOldOrdinaryCellFineBandAlias432 L hL p P]
  have h:actualOldOrdinarySpinCellIDFT432 L p*actualOldOrdinarySpinCellDFT432 L p=1:=
    (actualOldOrdinarySpinCellDFTInverse432 L hL p).1
  calc
    _=(actualOldOrdinarySpinCellIDFT432 L p*actualOldOrdinarySpinCellDFT432 L p)*
      actualOldOrdinaryCellAliasBandDiagonal432 L P*
      (actualOldOrdinarySpinCellIDFT432 L p*actualOldOrdinarySpinCellDFT432 L p):=by
      simp only [Matrix.mul_assoc]
    _=_:=by simp [h]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryCellFineBandAlias432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryCellFineBandDiagonalized432
