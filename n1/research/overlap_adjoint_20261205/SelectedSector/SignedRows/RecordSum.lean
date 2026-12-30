import SignedRows.ClassProduct

/-! Every ordered open record of a complete word is covered exactly once. The class sums can be moved past the original exterior coefficient, including collisions. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
variable {S K Y : Type} [DecidableEq S] [DecidableEq K]
variable [Fintype S] [Fintype K] [Nonempty K] [LinearOrder Y]

open ActualExteriorCoefficientRead851

omit [LinearOrder Y] in
theorem class_complete (a : S → Y → K → ℂ) (c : S → S → K → ℂ) (w : List S)
    (nd : w.Nodup) (len : w.length = Fintype.card S)
    (t : WickRecord S) (ht : t ∈ actualWickRecords w)
    (O : S → List Y) (q : List (S × Y)) (hq : q ∈ actualOpenPaths O t.opens) :
    (∑ τ, actualOpenPathCoef (openClass a τ) q * pairProduct (pairClass c τ) t.pairs) =
    actualOpenPathCoef (fun i y => ∑ k, a i y k) q * pairProduct (fun i j => ∑ k, c i j k) t.pairs := by
  have hp : (q.map Prod.fst ++ pairEndpoints t.pairs).Perm w := by
    rw [assignments_fst O t.opens q hq]
    exact actualWickRecordSlots w t ht
  have e := class_product a c q t.pairs (hp.nodup_iff.mpr nd)
  rw [hp.length_eq, len] at e
  have nz : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_left_cancel₀ (pow_ne_zero _ nz) e

theorem sum_terms {X Z : Type} [Fintype X] (l : List Z) (f : X → Z → ℂ) (g : Z → ℂ)
    (h : ∀ z ∈ l, ∑ x, f x z = g z) :
    (∑ x, (l.map (f x)).sum) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [h z (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

omit [DecidableEq S] [Fintype S] in
theorem expanded_record (O : S → List Y) (a : S → Y → ℂ) (c : S → S → ℂ)
    (t : WickRecord S) (y : Finset Y) :
    actualRecordTablePolynomial O a c t y =
      ((actualOpenPaths O t.opens).map fun q =>
        (t.sign * actualOutputCoefficient y (openProduct (signedBasis Y)
          (actualOpenPathWord (fun _ l => l) q))) *
          (actualOpenPathCoef a q * pairProduct c t.pairs)).sum := by
  rw [actualRecordTablePolynomial, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  rw [actualTableTerm]
  ring

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.class_complete
#print axioms XuGap.SignedRows.sum_terms
#print axioms XuGap.SignedRows.expanded_record
