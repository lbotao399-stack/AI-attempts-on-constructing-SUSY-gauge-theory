import SignedRows.EndpointFactors

/-! Exact multihomogeneity on the original table. Each occurrence gives one factor, whether it is a send, acceptance or open slot. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
variable {S Y : Type} [LinearOrder Y]

theorem scale_record (O : S → List Y) (a : S → Y → ℂ) (c : S → S → ℂ) (d : S → ℂ)
    (w : List S) (t : WickRecord S) (ht : t ∈ actualWickRecords w)
    (y : Finset Y) :
    actualRecordTablePolynomial O (fun i l => d i * a i l)
      (fun i j => (d i*d j)*c i j) t y =
    (w.map d).prod * actualRecordTablePolynomial O a c t y := by
  rw [expanded_record, expanded_record, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  rw [scaled_product O a c d w t ht q hq, mul_left_comm]

theorem scale_table [DecidableEq S] (O : S → List Y) (a : S → Y → ℂ) (c : S → S → ℂ)
    (d : S → ℂ) (w : List S) (y : Finset Y) :
    actualTableRead O (fun i l => d i * a i l) (fun i j => (d i*d j)*c i j) w y =
    (w.map d).prod * actualTableRead O a c w y := by
  rw [actualTablePolynomialExact, actualTablePolynomialExact, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left (fun t ht => scale_record O a c d w t ht y))

theorem scale_fin {n : ℕ} (O : Fin n → List Y) (a : Fin n → Y → ℂ)
    (c : Fin n → Fin n → ℂ) (d : Fin n → ℂ) (y : Finset Y) :
    actualTableRead O (fun i l => d i * a i l) (fun i j => (d i*d j)*c i j) (List.finRange n) y =
    (∏ i, d i) * actualTableRead O a c (List.finRange n) y := by
  rw [scale_table, List.finRange, List.map_ofFn, List.prod_ofFn]
  rfl

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.scale_record
#print axioms XuGap.SignedRows.scale_table
#print axioms XuGap.SignedRows.scale_fin
