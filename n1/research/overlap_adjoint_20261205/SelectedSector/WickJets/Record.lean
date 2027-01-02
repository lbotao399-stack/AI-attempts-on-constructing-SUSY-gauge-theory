import WickJets.Channels

/-! A linear identity on each actual signed record. The scalar factor includes its sign and the exact exterior coefficient. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open SignedRows ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851 ActualExteriorCoefficientRead851
variable {S Y B : Type} (key : S → B) (A : S → Y → ℂ) (C : S → S → ℂ)
variable [DecidableEq S] [LinearOrder Y] (O : S → List Y) (w : List S)
    (nd : w.Nodup) (r : S → row Y B) (i : S) (mem : i ∈ w)
    (a b : ℝ) (x y : row Y B) (t : Finset Y)

include nd mem in
theorem record_update (u : WickRecord S) (hu : u ∈ actualWickRecords w) :
    let read := fun v => actualRecordTablePolynomial O (opened A v) (paired key C v) u t
    read (Function.update r i (a • x + b • y)) =
      (a:ℂ) * read (Function.update r i x) + (b:ℂ) * read (Function.update r i y) := by
  simp only [expanded_record,← List.sum_map_mul_left,← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  have h : ((channels q ++ endpoints key u.pairs).map Prod.fst).Perm w := by
    rw [all_slots,assignments_fst O u.opens q hq]
    exact actualWickRecordSlots w u hu
  have eq := once r i a b x y _ (h.nodup_iff.mpr nd) (h.mem_iff.mpr mem)
  have mult (v : S → row Y B) :
      actualOpenPathCoef (opened A v) q * pairProduct (paired key C v) u.pairs =
        product v (channels q ++ endpoints key u.pairs) * (actualOpenPathCoef A q * pairProduct C u.pairs) := by
    rw [opened_product,paired_product]
    simp only [product,List.map_append,List.prod_append]
    ring
  rw [mult,mult,mult,eq]
  ring

include nd mem in
theorem table_update :
    let read := fun v => actualTableRead O (opened A v) (paired key C v) w t
    read (Function.update r i (a • x + b • y)) =
      (a:ℂ) * read (Function.update r i x) + (b:ℂ) * read (Function.update r i y) := by
  simp only [actualTablePolynomialExact,← List.sum_map_mul_left,← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun u hu =>
    record_update key A C O w nd r i mem a b x y t u hu)

end
end XuGap.WickJets
#print axioms XuGap.WickJets.record_update
#print axioms XuGap.WickJets.table_update
