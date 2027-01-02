import SignedRows.ClassReads

/-! Eliminate the two copies of every pair class and the one copy of every open class. Each untouched labeling variable contributes exactly its cardinality. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
variable {S K Y : Type} [DecidableEq S] [DecidableEq K]

variable [Fintype S] [Fintype K]

theorem class_pairs (c : S → S → K → ℂ) (ps : List (S × S)) (h : (pairEndpoints ps).Nodup) :
    (Fintype.card K : ℂ)^(pairEndpoints ps).length *
      (∑ τ, pairProduct (pairClass c τ) ps) =
    (Fintype.card K : ℂ)^Fintype.card S * pairProduct (fun i j => ∑ k, c i j k) ps := by
  induction ps with
  | nil => simp [pairEndpoints,pairProduct]
  | cons z ps ih =>
    rcases z with ⟨i,j⟩
    change (i::j::pairEndpoints ps).Nodup at h
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    change (Fintype.card K : ℂ)^((pairEndpoints ps).length+1+1) *
      (∑ τ, pairClass c τ i j * pairProduct (pairClass c τ) ps) =
      _ * ((∑ k, c i j k) * pairProduct (fun i j => ∑ k, c i j k) ps)
    rw [Nat.add_assoc, pow_add, mul_assoc, sum_pair c i j h.1.1 _
      (pair_away c ps h.1.2) (pair_away c ps h.2.1), mul_left_comm, ih h.2.2, mul_left_comm]

theorem class_product (a : S → Y → K → ℂ) (c : S → S → K → ℂ)
    (q : List (S × Y)) (ps : List (S × S))
    (h : (q.map Prod.fst ++ pairEndpoints ps).Nodup) :
    (Fintype.card K : ℂ)^(q.map Prod.fst ++ pairEndpoints ps).length *
      (∑ τ, actualOpenPathCoef (openClass a τ) q * pairProduct (pairClass c τ) ps) =
    (Fintype.card K : ℂ)^Fintype.card S *
      (actualOpenPathCoef (fun i y => ∑ k, a i y k) q * pairProduct (fun i j => ∑ k, c i j k) ps) := by
  induction q with
  | nil =>
    simp only [List.map_nil, List.nil_append, actualOpenPathCoef, List.prod_nil,one_mul] at h ⊢
    exact class_pairs c ps h
  | cons z q ih =>
    rcases z with ⟨i,y⟩
    simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_append, not_or] at h
    change (Fintype.card K : ℂ)^((q.map Prod.fst ++ pairEndpoints ps).length+1) *
      (∑ τ : S → K, (a i y (τ i) * actualOpenPathCoef (openClass a τ) q) *
        pairProduct (pairClass c τ) ps) =
      _ * (((∑ k, a i y k) * actualOpenPathCoef (fun i y => ∑ k, a i y k) q) *
        pairProduct (fun i j => ∑ k, c i j k) ps)
    simp only [mul_assoc, pow_succ]
    rw [sum_open i (a i y) _ (fun τ k => by
      rw [open_away a q h.1.1, pair_away c ps h.1.2]), mul_left_comm, ih h.2, mul_left_comm]

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.class_pairs
#print axioms XuGap.SignedRows.class_product
