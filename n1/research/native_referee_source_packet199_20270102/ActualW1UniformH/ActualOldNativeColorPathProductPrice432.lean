import ActualOccupiedCountableColourPath432
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.ENNReal.BigOperators
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
variable {I J K Read:Type}

def actualOldNativeColorPathEntryPrice432(A:ActualCountableColorPath I J Read)(i:I)(j:J)(c d:Fin 3):ℝ≥0∞:=
  ∑'p:A.Path i j,ENNReal.ofReal (A.weight i j p*‖A.coeff i j p c d‖)

def actualOldNativeColorPathMatrixPrice432(A:ActualCountableColorPath I J Read):
    (I×Fin 3)→(J×Fin 3)→ℝ≥0∞:=
  fun i j=>actualOldNativeColorPathEntryPrice432 A i.1 j.1 i.2 j.2

theorem actualOldNativeColorPathMulLeafPrice432(A:ActualCountableColorPath I J Read)
    (B:ActualCountableColorPath J K Read)(i:I)(j:J)(k:K)
    (p:A.Path i j)(q:B.Path j k)(c d:Fin 3):
    ENNReal.ofReal ((A.mul B).weight i k ⟨j,p,q⟩*‖(A.mul B).coeff i k ⟨j,p,q⟩ c d‖)≤
      ∑e:Fin 3,ENNReal.ofReal (A.weight i j p*‖A.coeff i j p c e‖)*
        ENNReal.ofReal (B.weight j k q*‖B.coeff j k q e d‖):=by
  have hA:=A.weight_nonneg i j p
  have hB:=B.weight_nonneg j k q
  change ENNReal.ofReal (A.weight i j p*B.weight j k q*
    ‖(A.coeff i j p*B.coeff j k q) c d‖)≤_
  simp only [Matrix.mul_apply]
  calc
    _ ≤ ENNReal.ofReal (A.weight i j p*B.weight j k q*
      ∑e:Fin 3,‖A.coeff i j p c e*B.coeff j k q e d‖):=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg hA hB))
    _ = _:=by
      rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro e _
        rw [norm_mul]
        have he:0≤A.weight i j p*‖A.coeff i j p c e‖:=mul_nonneg hA (norm_nonneg _)
        rw [←ENNReal.ofReal_mul he]
        congr 1
        ring
      · intro e _
        positivity

theorem actualOldNativeColorPathProductPrice432(A:ActualCountableColorPath I J Read)
    (B:ActualCountableColorPath J K Read)(i:I)(k:K)(c d:Fin 3):
    actualOldNativeColorPathEntryPrice432 (A.mul B) i k c d≤
      ∑'j:J,∑e:Fin 3,actualOldNativeColorPathEntryPrice432 A i j c e*
        actualOldNativeColorPathEntryPrice432 B j k e d:=by
  unfold actualOldNativeColorPathEntryPrice432
  change (∑'p:Σ j:J,A.Path i j×B.Path j k,ENNReal.ofReal
    ((A.mul B).weight i k p*‖(A.mul B).coeff i k p c d‖))≤_
  rw [ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro j
  rw [ENNReal.tsum_prod']
  calc
    _≤∑'p:A.Path i j,∑'q:B.Path j k,∑e:Fin 3,
        ENNReal.ofReal (A.weight i j p*‖A.coeff i j p c e‖)*
        ENNReal.ofReal (B.weight j k q*‖B.coeff j k q e d‖):=by
      apply ENNReal.tsum_le_tsum
      intro p
      apply ENNReal.tsum_le_tsum
      intro q
      exact actualOldNativeColorPathMulLeafPrice432 A B i j k p q c d
    _=_:=by
      let f:=fun (p:A.Path i j)(e:Fin 3)=>ENNReal.ofReal (A.weight i j p*‖A.coeff i j p c e‖)
      let g:=fun (q:B.Path j k)(e:Fin 3)=>ENNReal.ofReal (B.weight j k q*‖B.coeff j k q e d‖)
      change (∑'p,∑'q,∑e:Fin 3,f p e*g q e)=∑e:Fin 3,(∑'p,f p e)*(∑'q,g q e)
      calc
        _=(∑'p,∑'q,∑'e:Fin 3,f p e*g q e):=by simp only [tsum_fintype]
        _=(∑'p,∑'e:Fin 3,∑'q,f p e*g q e):=by
          apply tsum_congr
          intro p
          exact ENNReal.tsum_comm
        _=(∑'e:Fin 3,∑'p,∑'q,f p e*g q e):=ENNReal.tsum_comm
        _=_:=by simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,tsum_fintype]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorPathMulLeafPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorPathProductPrice432
