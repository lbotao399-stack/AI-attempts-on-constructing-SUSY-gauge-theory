import ActualOldOrdinaryMatrixParseval432
import ActualOldOrdinaryAliasCellDFT432
import ActualOldOrdinaryVariableSpinReal432
/-! Exact scalar centered alias DFT Parseval on real momentum
using the actual phase orthogonality p212. Complex strip
factor handled separately as a bounded diagonal, never star
of a complex momentum DFT. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped Matrix BigOperators ComplexConjugate
set_option maxHeartbeats 1200000

theorem actualOldOrdinaryScalarCellDFTRealStar432(L:ℕ)(p:HistMomentum)
    (hp:∀i,conj (p i)=p i)(l r:HistAlias L):
    conj (actualOldOrdinaryCellDFT432 L p r l)=actualOldOrdinaryCellIDFT432 L p l r:=by
  unfold actualOldOrdinaryCellDFT432 actualOldOrdinaryCellIDFT432
  rw [map_div₀,map_pow,map_natCast]
  congr 1
  rw [←actualOldOrdinaryAliasPhaseExisting432]
  unfold actualOldOrdinaryFineAliasPhase432
  rw [←Complex.exp_conj,←Complex.exp_neg]
  congr 1
  simp [map_sum,map_mul,Complex.conj_I,actualOldOrdinaryAliasMomentumReal432 L p l hp]

theorem actualOldOrdinaryAliasRealParseval432(L:ℕ)(hL:0<L)(p:HistMomentum)
    (hp:∀i,conj (p i)=p i)(F:HistAlias L→ℂ):
    ∑r:HistAlias L,‖actualOldOrdinaryAliasInverse432 L p F r‖^2=
      ∑l:HistAlias L,‖F l‖^2:=by
  let U:=actualOldOrdinaryCellDFT432 L p
  let V:=actualOldOrdinaryCellIDFT432 L p
  have hVU:V*U=1:=(actualOldOrdinaryCellDFTInverse432 L hL p).1
  have hstar(l r:HistAlias L):conj (U r l)=V l r:=
    actualOldOrdinaryScalarCellDFTRealStar432 L p hp l r
  have hG(r:HistAlias L):(U*ᵥF) r=actualOldOrdinaryAliasInverse432 L p F r:=by
    unfold U Matrix.mulVec dotProduct actualOldOrdinaryCellDFT432 actualOldOrdinaryAliasInverse432
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl;intro l _
    rw [actualOldOrdinaryAliasPhaseExisting432]
    ring
  simpa only [hG] using actualOldOrdinaryMatrixParseval432 U V hVU hstar F

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryScalarCellDFTRealStar432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasRealParseval432
