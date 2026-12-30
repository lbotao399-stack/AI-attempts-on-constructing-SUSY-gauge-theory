import RetainedPaths.Products

/-! Sum the prepared table simultaneously over all slot labels. The endpoints exhaust the word, so all auxiliary cardinalities cancel, including for the empty word. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
variable {n : ℕ} {Y : Type} {K : Fin n → Type}
variable (a : ∀ i : Fin n, Y → K i → ℂ) (c : ∀ i j : Fin n, K i → K j → ℂ)

variable [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]

theorem exact_record (t : WickRecord (Fin n)) (ht : t ∈ actualWickRecords (List.finRange n))
    (O : Fin n → List Y) (q : List (Fin n × Y)) (hq : q ∈ actualOpenPaths O t.opens) :
    (∑ τ, actualOpenPathCoef (pickOpen a τ) q * pairProduct (pickPair c τ) t.pairs) =
    actualOpenPathCoef (fun i y => ∑ p, a i y p) q *
      pairProduct (fun i j => ∑ p, ∑ r, c i j p r) t.pairs := by
  have hp : (q.map Prod.fst ++ pairEndpoints t.pairs).Perm (List.finRange n) := by
    rw [assignments_fst O t.opens q hq]
    exact actualWickRecordSlots _ t ht
  have e := record_sum a c q t.pairs (hp.nodup_iff.mpr (List.nodup_finRange n))
  have he : choices K (q.map Prod.fst ++ pairEndpoints t.pairs) =
      (Fintype.card (∀ i, K i) : ℂ) := by
    rw [choices, (hp.map _).prod_eq, List.finRange, List.map_ofFn, List.prod_ofFn,
      Fintype.card_pi, Nat.cast_prod]
    rfl
  rw [he] at e
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) e

variable [LinearOrder Y]

theorem resolve_record (O : Fin n → List Y)
    (t : WickRecord (Fin n)) (ht : t ∈ actualWickRecords (List.finRange n)) (y : Finset Y) :
    (∑ τ, actualRecordTablePolynomial O (pickOpen a τ) (pickPair c τ) t y) =
    actualRecordTablePolynomial O (fun i l => ∑ p, a i l p)
      (fun i j => ∑ p, ∑ r, c i j p r) t y := by
  simp only [expanded_record]
  apply sum_terms
  intro q hq
  rw [← Finset.mul_sum, exact_record a c t ht O q hq]

theorem resolve_table (O : Fin n → List Y) (y : Finset Y) :
    (∑ τ, actualTableRead O (pickOpen a τ) (pickPair c τ) (List.finRange n) y) =
    actualTableRead O (fun i l => ∑ p, a i l p)
      (fun i j => ∑ p, ∑ r, c i j p r) (List.finRange n) y := by
  simp only [actualTablePolynomialExact]
  exact sum_terms (actualWickRecords (List.finRange n))
    (fun τ t => actualRecordTablePolynomial O (pickOpen a τ) (pickPair c τ) t y)
    (fun t => actualRecordTablePolynomial O (fun i l => ∑ p, a i l p)
      (fun i j => ∑ p, ∑ r, c i j p r) t y)
    (fun t ht => resolve_record a c O t ht y)

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.exact_record
#print axioms XuGap.RetainedPaths.resolve_record
#print axioms XuGap.RetainedPaths.resolve_table
