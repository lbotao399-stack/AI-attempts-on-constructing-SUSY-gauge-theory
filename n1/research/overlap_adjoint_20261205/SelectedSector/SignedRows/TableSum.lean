import SignedRows.RecordSum

/-! The exact signed table is a sum over class vectors. No expansion into absolute pairings and no total order on the classes is required. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
variable {S K Y : Type} [DecidableEq S] [DecidableEq K]
variable [Fintype S] [Fintype K] [Nonempty K] [LinearOrder Y]

theorem class_record (O : S → List Y) (a : S → Y → K → ℂ) (c : S → S → K → ℂ)
    (w : List S) (nd : w.Nodup) (len : w.length = Fintype.card S)
    (t : WickRecord S) (ht : t ∈ actualWickRecords w) (y : Finset Y) :
    (∑ τ, actualRecordTablePolynomial O (openClass a τ) (pairClass c τ) t y) =
    actualRecordTablePolynomial O (fun i l => ∑ k, a i l k) (fun i j => ∑ k, c i j k) t y := by
  simp only [expanded_record]
  apply sum_terms
  intro q hq
  rw [← Finset.mul_sum, class_complete a c w nd len t ht O q hq]

theorem table_classes (O : S → List Y) (a : S → Y → K → ℂ) (c : S → S → K → ℂ)
    (w : List S) (nd : w.Nodup) (len : w.length = Fintype.card S) (y : Finset Y) :
    (∑ τ, actualTableRead O (openClass a τ) (pairClass c τ) w y) =
    actualTableRead O (fun i l => ∑ k, a i l k) (fun i j => ∑ k, c i j k) w y := by
  simp only [actualTablePolynomialExact]
  exact sum_terms (actualWickRecords w)
    (fun τ t => actualRecordTablePolynomial O (openClass a τ) (pairClass c τ) t y)
    (fun t => actualRecordTablePolynomial O (fun i l => ∑ k, a i l k)
      (fun i j => ∑ k, c i j k) t y)
    (fun t ht => class_record O a c w nd len t ht y)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.class_record
#print axioms XuGap.SignedRows.table_classes
