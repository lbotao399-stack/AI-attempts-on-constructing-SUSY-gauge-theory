import SignedRows.RecordSum

/-! A pair contributes the product of the two endpoint factors regardless of contraction order. The open output coordinates and the sign are left untouched. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
variable {S K Y : Type}

theorem scaled_pairs (c : S → S → ℂ) (d : S → ℂ) (ps : List (S × S)) :
    pairProduct (fun i j => (d i * d j) * c i j) ps =
    ((pairEndpoints ps).map d).prod * pairProduct c ps := by
  induction ps with
  | nil => simp [pairProduct, pairEndpoints]
  | cons z ps ih =>
    change (d z.1*d z.2 * c z.1 z.2) * pairProduct (fun i j => (d i*d j)*c i j) ps =
      (d z.1*(d z.2*((pairEndpoints ps).map d).prod)) * (c z.1 z.2 * pairProduct c ps)
    rw [ih]
    ring

theorem scaled_opens (a : S → Y → ℂ) (d : S → ℂ) (q : List (S × Y)) :
    actualOpenPathCoef (fun i y => d i * a i y) q =
    ((q.map Prod.fst).map d).prod * actualOpenPathCoef a q := by
  induction q with
  | nil => simp [actualOpenPathCoef]
  | cons z q ih =>
    change d z.1*a z.1 z.2 * actualOpenPathCoef (fun i y => d i*a i y) q =
      (d z.1*((q.map Prod.fst).map d).prod) * (a z.1 z.2 * actualOpenPathCoef a q)
    rw [ih]
    ring

theorem scaled_product (O : S → List Y) (a : S → Y → ℂ) (c : S → S → ℂ) (d : S → ℂ)
    (w : List S) (t : WickRecord S) (ht : t ∈ actualWickRecords w)
    (q : List (S × Y)) (hq : q ∈ actualOpenPaths O t.opens) :
    actualOpenPathCoef (fun i y => d i * a i y) q *
      pairProduct (fun i j => (d i * d j)*c i j) t.pairs =
    (w.map d).prod * (actualOpenPathCoef a q * pairProduct c t.pairs) := by
  have e := ((actualWickRecordSlots w t ht).map d).prod_eq
  rw [recordSlots, List.map_append, List.prod_append] at e
  rw [scaled_opens,scaled_pairs,assignments_fst O t.opens q hq, ← e]
  ring

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.scaled_pairs
#print axioms XuGap.SignedRows.scaled_opens
#print axioms XuGap.SignedRows.scaled_product
