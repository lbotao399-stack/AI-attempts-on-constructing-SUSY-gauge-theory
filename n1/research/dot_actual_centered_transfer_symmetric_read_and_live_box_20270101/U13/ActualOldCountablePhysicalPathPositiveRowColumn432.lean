import ActualOldCountablePhysicalPathPositiveProduct432

/-! Actual native complete path row/column composition.
Every color and intermediate spin/site sum is before taking
the positive bound. Source-only ENNReal Tonelli. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators ENNReal Matrix
noncomputable section
namespace ActualCountableColorPath
variable {I J K Read:Type}

theorem positiveRowMass_mul_le (A:ActualCountableColorPath I J Read)
    (B:ActualCountableColorPath J K Read)(i:I)(c:Fin 3)(b:ℝ≥0∞)
    (hB:∀j e,B.positiveRowMass j e≤b):
    (A.mul B).positiveRowMass i c≤A.positiveRowMass i c*b:=by
  unfold positiveRowMass
  calc
    _≤∑'k:K,∑'d:Fin 3,∑'j:J,∑'e:Fin 3,
        A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=
      ENNReal.tsum_le_tsum(fun k=>ENNReal.tsum_le_tsum(fun d=>positiveEntryMass_mul_le A B i k c d))
    _=∑'j:J,∑'e:Fin 3,A.positiveEntryMass i j c e*B.positiveRowMass j e:=by
      calc
        _=∑'k:K,∑'j:J,∑'d:Fin 3,∑'e:Fin 3,
            A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
          apply tsum_congr
          intro k
          rw [ENNReal.tsum_comm]
        _=∑'j:J,∑'k:K,∑'d:Fin 3,∑'e:Fin 3,
            A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
          rw [ENNReal.tsum_comm]
        _=_:=by
          apply tsum_congr
          intro j
          calc
            _=∑'k:K,∑'e:Fin 3,∑'d:Fin 3,
                A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
              apply tsum_congr
              intro k
              rw [ENNReal.tsum_comm]
            _=∑'e:Fin 3,∑'k:K,∑'d:Fin 3,
                A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
              rw [ENNReal.tsum_comm]
            _=_:=by simp only [positiveRowMass,ENNReal.tsum_mul_left]
    _≤∑'j:J,∑'e:Fin 3,A.positiveEntryMass i j c e*b:=
      ENNReal.tsum_le_tsum(fun j=>ENNReal.tsum_le_tsum(fun e=>mul_le_mul_left' (hB j e) _))
    _=_:=by simp only [ENNReal.tsum_mul_right]

theorem positiveColumnMass_mul_le (A:ActualCountableColorPath I J Read)
    (B:ActualCountableColorPath J K Read)(k:K)(d:Fin 3)(a:ℝ≥0∞)
    (hA:∀j e,A.positiveColumnMass j e≤a):
    (A.mul B).positiveColumnMass k d≤a*B.positiveColumnMass k d:=by
  unfold positiveColumnMass
  calc
    _≤∑'i:I,∑'c:Fin 3,∑'j:J,∑'e:Fin 3,
        A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=
      ENNReal.tsum_le_tsum(fun i=>ENNReal.tsum_le_tsum(fun c=>positiveEntryMass_mul_le A B i k c d))
    _=∑'j:J,∑'e:Fin 3,A.positiveColumnMass j e*B.positiveEntryMass j k e d:=by
      calc
        _=∑'i:I,∑'j:J,∑'c:Fin 3,∑'e:Fin 3,
            A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
          apply tsum_congr
          intro i
          rw [ENNReal.tsum_comm]
        _=∑'j:J,∑'i:I,∑'c:Fin 3,∑'e:Fin 3,
            A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
          rw [ENNReal.tsum_comm]
        _=_:=by
          apply tsum_congr
          intro j
          calc
            _=∑'i:I,∑'e:Fin 3,∑'c:Fin 3,
                A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
              apply tsum_congr
              intro i
              rw [ENNReal.tsum_comm]
            _=∑'e:Fin 3,∑'i:I,∑'c:Fin 3,
                A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
              rw [ENNReal.tsum_comm]
            _=_:=by simp only [positiveColumnMass,ENNReal.tsum_mul_right]
    _≤∑'j:J,∑'e:Fin 3,a*B.positiveEntryMass j k e d:=
      ENNReal.tsum_le_tsum(fun j=>ENNReal.tsum_le_tsum(fun e=>mul_le_mul_right' (hA j e) _))
    _=_:=by simp only [ENNReal.tsum_mul_left]

end ActualCountableColorPath
end
end Step17Source.Occupied.Marked
