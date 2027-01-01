import ActualOldHistoryBandPhysicalCompletePrices432

/-! Positive countable mass of the literal native path algebra,
before signed sums. ENNReal Tonelli retains every intermediate
spin/site and every repeated path label. Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators ENNReal Matrix
noncomputable section
namespace ActualCountableColorPath
variable {I J K Read:Type}
def pricedEntry (A:ActualCountableColorPath I J Read)
    (i:I)(j:J)(p:A.Path i j)(c d:Fin 3):ℝ≥0∞:=
  ENNReal.ofReal (‖A.coeff i j p c d‖*A.weight i j p)

def positiveEntryMass (A:ActualCountableColorPath I J Read)
    (i:I)(j:J)(c d:Fin 3):ℝ≥0∞:=
  ∑'p:A.Path i j,A.pricedEntry i j p c d

def positiveRowMass (A:ActualCountableColorPath I J Read)(i:I)(c:Fin 3):ℝ≥0∞:=
  ∑'j:J,∑'d:Fin 3,A.positiveEntryMass i j c d

def positiveColumnMass (A:ActualCountableColorPath I J Read)(j:J)(d:Fin 3):ℝ≥0∞:=
  ∑'i:I,∑'c:Fin 3,A.positiveEntryMass i j c d

theorem pricedEntry_mul_le (A:ActualCountableColorPath I J Read)
    (B:ActualCountableColorPath J K Read)
    (i:I)(k:K)(p:(A.mul B).Path i k)(c d:Fin 3):
    (A.mul B).pricedEntry i k p c d≤
      ∑e:Fin 3,A.pricedEntry i p.1 p.2.1 c e*B.pricedEntry p.1 k p.2.2 e d:=by
  unfold pricedEntry
  simp only [mul,Matrix.mul_apply]
  calc
    _≤ENNReal.ofReal ((∑e:Fin 3,‖A.coeff i p.1 p.2.1 c e*B.coeff p.1 k p.2.2 e d‖)*
        (A.weight i p.1 p.2.1*B.weight p.1 k p.2.2)):=by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (norm_sum_le _ _)
        (mul_nonneg (A.weight_nonneg _ _ _) (B.weight_nonneg _ _ _))
    _=_:=by
      rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro e _
        rw [norm_mul]
        rw [show ‖A.coeff i p.1 p.2.1 c e‖*‖B.coeff p.1 k p.2.2 e d‖*
          (A.weight i p.1 p.2.1*B.weight p.1 k p.2.2)=
          (‖A.coeff i p.1 p.2.1 c e‖*A.weight i p.1 p.2.1)*
          (‖B.coeff p.1 k p.2.2 e d‖*B.weight p.1 k p.2.2) by ring]
        rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (A.weight_nonneg _ _ _))]
      · intro e _
        positivity

/-- Exact matrix-style envelope for the true complete path label
product. The RHS is the sum of positive path masses, not the
product of signed path sums. -/
theorem positiveEntryMass_mul_le (A:ActualCountableColorPath I J Read)
    (B:ActualCountableColorPath J K Read)
    (i:I)(k:K)(c d:Fin 3):
    (A.mul B).positiveEntryMass i k c d≤
      ∑'j:J,∑'e:Fin 3,A.positiveEntryMass i j c e*B.positiveEntryMass j k e d:=by
  unfold positiveEntryMass
  calc
    _≤∑'p:(A.mul B).Path i k,∑e:Fin 3,A.pricedEntry i p.1 p.2.1 c e*
          B.pricedEntry p.1 k p.2.2 e d:=
      ENNReal.tsum_le_tsum (pricedEntry_mul_le A B i k · c d)
    _=_:=by
      change (∑'p:Σj:J,A.Path i j×B.Path j k,_) = _
      rw [ENNReal.tsum_sigma]
      apply tsum_congr
      intro j
      rw [ENNReal.tsum_prod]
      calc
        _=∑'p:A.Path i j,∑'q:B.Path j k,∑'e:Fin 3,
            A.pricedEntry i j p c e*B.pricedEntry j k q e d:=by
          simp only [tsum_fintype]
        _=∑'p:A.Path i j,∑'e:Fin 3,∑'q:B.Path j k,
            A.pricedEntry i j p c e*B.pricedEntry j k q e d:=by
          apply tsum_congr
          intro p
          rw [ENNReal.tsum_comm]
        _=∑'e:Fin 3,∑'p:A.Path i j,∑'q:B.Path j k,
            A.pricedEntry i j p c e*B.pricedEntry j k q e d:=by
          rw [ENNReal.tsum_comm]
        _=_:=by simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]

end ActualCountableColorPath
end
end Step17Source.Occupied.Marked
