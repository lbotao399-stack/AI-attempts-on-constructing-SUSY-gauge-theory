import ActualOldOrdinaryCountablePositiveShape432
import ActualOldOrdinaryOriginalBandProjectionBank432
/-! Generic positive count over exact endpoint test for this
actual ordinary band path: fixed displacement+orders+intermediate
spin has one physical destination and one physical source; only four
spin and three color slots can remain. No physical volume. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators ENNReal Matrix
set_option maxHeartbeats 1800000
variable {S P:Type*}[Fintype S][DecidableEq S]
theorem actualOldOrdinaryBandEndpointMassRow432(f: (S×Fin 4)→P→Fin 3→ℝ≥0∞)
    (endp:P→S)(F:P→ℝ≥0∞)
    (h:∀y p e,f y p e ≤ (if y.1=endp p then F p else 0)):
    (∑'y:S×Fin 4,∑'e:Fin 3,∑'p:P,f y p e)≤12*(∑'p:P,F p):=by
  calc
    _=∑'p:P,∑'y:S×Fin 4,∑'e:Fin 3,f y p e:=by
      calc
        _=∑'y:S×Fin 4,∑'p:P,∑'e:Fin 3,f y p e:=by apply tsum_congr;intro y;rw [ENNReal.tsum_comm]
        _=_:=by rw [ENNReal.tsum_comm]
    _≤∑'p:P,∑'y:S×Fin 4,∑'e:Fin 3,if y.1=endp p then F p else 0:=
      ENNReal.tsum_le_tsum (fun p=>ENNReal.tsum_le_tsum (fun y=>ENNReal.tsum_le_tsum (fun e=>h y p e)))
    _=12*(∑'p:P,F p):=by
      have he(p:P):(∑'y:S×Fin 4,∑'e:Fin 3,if y.1=endp p then F p else 0)=12*F p:=by
        simp only [tsum_fintype,Fintype.sum_prod_type,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
        rw [Finset.sum_eq_single (endp p)]
        · simp
          ring
        · intro x _ hx;simp [hx]
        · simp
      simp_rw [he,ENNReal.tsum_mul_left]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryBandEndpointMassRow432
