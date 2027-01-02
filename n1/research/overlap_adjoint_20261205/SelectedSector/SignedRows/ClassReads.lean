import SignedRows.ClassSwap

/-! Read dependence for the two actual Wick lists. The open assignments have exactly the same ordered occurrence labels as the record. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
variable {S K Y : Type} [DecidableEq S] [DecidableEq K]

omit [DecidableEq S] in
theorem assignments_fst (O : S → List Y) (w : List S) :
    ∀ q ∈ actualOpenPaths O w, q.map Prod.fst = w := by
  induction w with
  | nil => simp [actualOpenPaths]
  | cons i w ih =>
    intro q hq
    obtain ⟨y,_,he⟩ := List.mem_flatMap.mp hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    rw [List.map_cons, ih z hz]

def openClass (a : S → Y → K → ℂ) (τ : S → K) (i : S) (y : Y) := a i y (τ i)

omit [DecidableEq K] in
theorem open_away (a : S → Y → K → ℂ) (q : List (S × Y)) {i : S}
    (h : i ∉ q.map Prod.fst) (τ : S → K) (k : K) :
    actualOpenPathCoef (openClass a (Function.update τ i k)) q =
    actualOpenPathCoef (openClass a τ) q := by
  unfold actualOpenPathCoef
  congr 1
  apply List.map_congr_left
  intro j hj
  have ne : j.1 ≠ i := fun e => h (List.mem_map.mpr ⟨j,hj,e⟩)
  rw [openClass, Function.update_of_ne ne]
  rfl

theorem pair_away (c : S → S → K → ℂ) (ps : List (S × S)) {i : S}
    (h : i ∉ pairEndpoints ps) (τ : S → K) (k : K) :
    pairProduct (pairClass c (Function.update τ i k)) ps =
    pairProduct (pairClass c τ) ps := by
  unfold pairProduct
  congr 1
  apply List.map_congr_left
  intro j hj
  have n1 : j.1 ≠ i := by
    rintro rfl
    exact h (List.mem_flatMap.mpr ⟨j,hj,by simp⟩)
  have n2 : j.2 ≠ i := by
    rintro rfl
    exact h (List.mem_flatMap.mpr ⟨j,hj,by simp⟩)
  simp only [pairClass, Function.update_of_ne n1, Function.update_of_ne n2]

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.assignments_fst
#print axioms XuGap.SignedRows.openClass
#print axioms XuGap.SignedRows.open_away
#print axioms XuGap.SignedRows.pair_away
