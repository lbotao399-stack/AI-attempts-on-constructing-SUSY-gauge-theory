import WickJets.Atoms

/-! Separate the fixed open and contraction envelopes from real multilinear row variables. An unmarked receiver is evaluated at one. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open SignedRows ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851 ActualExteriorCoefficientRead851
variable {S Y B : Type} (key : S → B) (A : S → Y → ℂ) (C : S → S → ℂ)

abbrev row (Y B : Type) := Option (Y ⊕ B) → ℂ

def opened (r : S → row Y B) (i : S) (y : Y) :=
  r i (some (Sum.inl y)) * A i y

def paired (r : S → row Y B) (i j : S) :=
  (r i (some (Sum.inr (key j))) * r j none) * C i j

def channels (q : List (S × Y)) : List (S × Option (Y ⊕ B)) :=
  q.map fun t => (t.1, some (Sum.inl t.2))

def endpoints (p : List (S × S)) : List (S × Option (Y ⊕ B)) :=
  p.flatMap fun t => [(t.1,some (Sum.inr (key t.2))),(t.2,none)]

theorem all_slots (q : List (S × Y)) (p : List (S × S)) :
    ((channels q ++ endpoints key p).map Prod.fst) = q.map Prod.fst ++ pairEndpoints p := by
  rw [List.map_append,channels,List.map_map]
  apply congrArg (List.append (q.map Prod.fst))
  induction p with
  | nil => rfl
  | cons i p ih =>
    change i.1 :: i.2 :: ((endpoints (Y := Y) key p).map Prod.fst) =
      i.1 :: i.2 :: pairEndpoints p
    rw [ih]

theorem opened_product (r : S → row Y B) (q : List (S × Y)) :
    actualOpenPathCoef (opened A r) q =
      product r (channels q) * actualOpenPathCoef A q := by
  induction q with
  | nil => simp [product,channels,actualOpenPathCoef]
  | cons i q ih =>
    change r i.1 (some (Sum.inl i.2)) * A i.1 i.2 * actualOpenPathCoef (opened A r) q =
      (r i.1 (some (Sum.inl i.2)) * product r (channels q)) * (A i.1 i.2 * actualOpenPathCoef A q)
    rw [ih]
    ring

theorem paired_product (r : S → row Y B) (l : List (S × S)) :
    pairProduct (paired key C r) l =
      product r (endpoints key l) * pairProduct C l := by
  induction l with
  | nil => simp [product,endpoints,pairProduct]
  | cons i l ih =>
    change r i.1 (some (Sum.inr (key i.2))) * r i.2 none * C i.1 i.2 *
      pairProduct (paired key C r) l =
      (r i.1 (some (Sum.inr (key i.2))) * (r i.2 none * product r (endpoints key l))) *
      (C i.1 i.2 * pairProduct C l)
    rw [ih]
    ring

end
end XuGap.WickJets
#print axioms XuGap.WickJets.row
#print axioms XuGap.WickJets.opened
#print axioms XuGap.WickJets.paired
#print axioms XuGap.WickJets.channels
#print axioms XuGap.WickJets.endpoints
#print axioms XuGap.WickJets.all_slots
#print axioms XuGap.WickJets.opened_product
#print axioms XuGap.WickJets.paired_product
