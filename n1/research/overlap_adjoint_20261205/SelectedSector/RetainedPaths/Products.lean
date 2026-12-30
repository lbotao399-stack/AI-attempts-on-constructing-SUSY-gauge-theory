import RetainedPaths.Exchange

/-! Eliminate the occurrence labels of one ordered Wick record before evaluating its sign or the exterior output. The two labels of a contracted pair are summed only on its actual endpoints. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
variable {S Y : Type} [DecidableEq S] {K : S → Type}
variable (a : ∀ i : S, Y → K i → ℂ) (c : ∀ i j : S, K i → K j → ℂ)

def pickOpen (τ : ∀ i, K i) (i : S) (y : Y) := a i y (τ i)
def pickPair (τ : ∀ i, K i) (i j : S) := c i j (τ i) (τ j)

theorem pair_unaffected (ps : List (S × S)) {i : S}
    (h : i ∉ pairEndpoints ps) (τ : ∀ i, K i) (t : K i) :
    pairProduct (pickPair c (Function.update τ i t)) ps =
    pairProduct (pickPair c τ) ps := by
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
  simp only [pickPair, Function.update_of_ne n1, Function.update_of_ne n2]

theorem open_unaffected (q : List (S × Y)) {i : S}
    (h : i ∉ q.map Prod.fst) (τ : ∀ i, K i) (t : K i) :
    actualOpenPathCoef (pickOpen a (Function.update τ i t)) q =
    actualOpenPathCoef (pickOpen a τ) q := by
  unfold actualOpenPathCoef
  congr 1
  apply List.map_congr_left
  intro j hj
  have ne : j.1 ≠ i := fun e => h (List.mem_map.mpr ⟨j,hj,e⟩)
  simp only [pickOpen, Function.update_of_ne ne]

variable [Fintype S] [∀ i, Fintype (K i)]

def choices (K : S → Type) [∀ i, Fintype (K i)] (w : List S) :=
  (w.map fun i => (Fintype.card (K i) : ℂ)).prod

theorem pairs_sum (ps : List (S × S)) (h : (pairEndpoints ps).Nodup) :
    choices K (pairEndpoints ps) * (∑ τ, pairProduct (pickPair c τ) ps) =
    (Fintype.card (∀ i, K i) : ℂ) * pairProduct (fun i j => ∑ p, ∑ q, c i j p q) ps := by
  induction ps with
  | nil => simp [pairEndpoints,pairProduct,choices]
  | cons z ps ih =>
    rcases z with ⟨i,j⟩
    change (i::j::pairEndpoints ps).Nodup at h
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    change ((Fintype.card (K i):ℂ) * (Fintype.card (K j) * choices K (pairEndpoints ps))) *
      (∑ τ, c i j (τ i) (τ j) * pairProduct (pickPair c τ) ps) =
      _ * ((∑ p, ∑ q, c i j p q) * pairProduct (fun i j => ∑ p, ∑ q, c i j p q) ps)
    rw [mul_comm _ (choices K _), mul_left_comm _ (choices K _), mul_assoc, mul_assoc,
      double_sum i j h.1.1 (c i j) _ (pair_unaffected c ps h.1.2) (pair_unaffected c ps h.2.1),
      mul_left_comm, ih h.2.2, mul_left_comm]

theorem record_sum (q : List (S × Y)) (ps : List (S × S))
    (h : (q.map Prod.fst ++ pairEndpoints ps).Nodup) :
    choices K (q.map Prod.fst ++ pairEndpoints ps) *
      (∑ τ, actualOpenPathCoef (pickOpen a τ) q * pairProduct (pickPair c τ) ps) =
    (Fintype.card (∀ i, K i) : ℂ) *
      (actualOpenPathCoef (fun i y => ∑ t, a i y t) q *
        pairProduct (fun i j => ∑ p, ∑ q, c i j p q) ps) := by
  induction q with
  | nil =>
    simp only [List.map_nil, List.nil_append, actualOpenPathCoef, List.prod_nil,one_mul] at h ⊢
    exact pairs_sum c ps h
  | cons z q ih =>
    rcases z with ⟨i,y⟩
    simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_append, not_or] at h
    change ((Fintype.card (K i):ℂ)*choices K (q.map Prod.fst ++ pairEndpoints ps)) *
      (∑ τ : ∀ i, K i, (a i y (τ i) * actualOpenPathCoef (pickOpen a τ) q) *
        pairProduct (pickPair c τ) ps) =
      _ * (((∑ t, a i y t) * actualOpenPathCoef (fun i y => ∑ t, a i y t) q) *
        pairProduct (fun i j => ∑ p, ∑ q, c i j p q) ps)
    rw [mul_comm _ (choices K _),mul_assoc]
    simp only [mul_assoc]
    rw [single_sum i (a i y) _ (fun τ k => by
      rw [open_unaffected a q h.1.1, pair_unaffected c ps h.1.2]), mul_left_comm, ih h.2, mul_left_comm]

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.pickOpen
#print axioms XuGap.RetainedPaths.pickPair
#print axioms XuGap.RetainedPaths.pair_unaffected
#print axioms XuGap.RetainedPaths.open_unaffected
#print axioms XuGap.RetainedPaths.choices
#print axioms XuGap.RetainedPaths.pairs_sum
#print axioms XuGap.RetainedPaths.record_sum
