import ActualOldNativeHeldTreeReadUnified432

/-! Actual previous physical trace reindex: both windows use the actual
common physical trace coordinates and the same literal midpoint patch
finsets. The surrounding selected active sets may differ. Inactive
identity completion is retained, not replaced by an inverse of the
trace sub-Gram. Source candidate, not a strict replay. -/
namespace XuGap.Sprint19
open Matrix Finset
open scoped BigOperators Matrix
noncomputable section
variable {I G R : Type*} [DecidableEq G] [Fintype R]

def actualEmittedPhysicalTraceWindowsJan02
    (loc : I ↪ G) (active : Finset G) (patch : I → Finset G)
    (center : ∀ i, loc i ∈ patch i) (live : ∀ i, loc i ∈ active) : Windows I G :=
  ⟨loc,active,patch,center,live⟩

variable (loc : I ↪ G) (P : I → Finset G)
  (hc : ∀ i, loc i ∈ P i)
  (S S' : Finset G) (hS : ∀ i, loc i ∈ S) (hS' : ∀ i, loc i ∈ S')
  (A A' : Rows G R)
local notation "W" => actualEmittedPhysicalTraceWindowsJan02 loc S P hc hS
local notation "W'" => actualEmittedPhysicalTraceWindowsJan02 loc S' P hc hS'

theorem actualEmittedTraceGramLocalJan02 (i : I)
    (hm : ∀ x ∈ P i, x ∈ S ↔ x ∈ S')
    (hL : ∀ x ∈ P i, ∀ r, A.L r x = A'.L r x) :
    W.gram A i = W'.gram A' i := by
  classical
  ext x y
  unfold Windows.gram Windows.coeff
  simp only [actualEmittedPhysicalTraceWindowsJan02, Matrix.of_apply]
  simp only [hL x x.property, hL y y.property, hm x x.property,
    hm y y.property]

theorem actualEmittedTraceSourceLocalJan02 (i : I)
    (hm : ∀ x ∈ P i, x ∈ S ↔ x ∈ S')
    (hL : ∀ x ∈ P i, ∀ r, A.L r x = A'.L r x)
    (hf : ∀ r, A.f r = A'.f r ∨ ∀ x ∈ P i, A.L r x = 0) :
    W.source A i = W'.source A' i := by
  classical
  funext x
  unfold Windows.source Windows.coeff
  simp only [actualEmittedPhysicalTraceWindowsJan02, hL x x.property,
    hm x x.property]
  apply Finset.sum_congr rfl
  intro r _
  rcases hf r with h | h
  · rw [h]
  · have hz : A'.L r x = 0 := (hL x x.property r).symm.trans (h x x.property)
    simp [hz]

theorem actualEmittedTraceColumnLocalJan02 (i : I)
    (hm : ∀ x ∈ P i, x ∈ S ↔ x ∈ S')
    (hL : ∀ x ∈ P i, ∀ r, A.L r x = A'.L r x) :
    W.col A i = W'.col A' i := by
  classical
  unfold Windows.col
  rw [actualEmittedTraceGramLocalJan02 loc P hc S S' hS hS' A A' i hm hL]
  rfl

theorem actualEmittedTraceMeanLocalJan02 (i : I)
    (hm : ∀ x ∈ P i, x ∈ S ↔ x ∈ S')
    (hL : ∀ x ∈ P i, ∀ r, A.L r x = A'.L r x)
    (hf : ∀ r, A.f r = A'.f r ∨ ∀ x ∈ P i, A.L r x = 0) :
    W.mean A i = W'.mean A' i := by
  classical
  unfold Windows.mean
  rw [actualEmittedTraceColumnLocalJan02 loc P hc S S' hS hS' A A' i hm hL,
    actualEmittedTraceSourceLocalJan02 loc P hc S S' hS hS' A A' i hm hL hf]

theorem actualEmittedTraceEntryLocalJan02 (i : I) (x : G)
    (hm : ∀ x ∈ P i, x ∈ S ↔ x ∈ S')
    (hL : ∀ x ∈ P i, ∀ r, A.L r x = A'.L r x) :
    W.entry A i x = W'.entry A' i x := by
  classical
  unfold Windows.entry
  change (if hx : x ∈ P i then W.col A i ⟨x,hx⟩ else 0) =
    (if hx : x ∈ P i then W'.col A' i ⟨x,hx⟩ else 0)
  rw [actualEmittedTraceColumnLocalJan02 loc P hc S S' hS hS' A A' i hm hL]

theorem actualEmittedTraceCovarianceLocalJan02
    (hm : ∀ i, ∀ x ∈ P i, x ∈ S ↔ x ∈ S')
    (hL : ∀ i, ∀ x ∈ P i, ∀ r, A.L r x = A'.L r x) :
    W.cov A = W'.cov A' := by
  classical
  ext i j
  unfold Windows.cov
  simp only [Matrix.of_apply]
  change (W.entry A i (loc j) + W.entry A j (loc i))/2 =
    (W'.entry A' i (loc j) + W'.entry A' j (loc i))/2
  rw [actualEmittedTraceEntryLocalJan02 loc P hc S S' hS hS' A A' i _ (hm i) (hL i),
    actualEmittedTraceEntryLocalJan02 loc P hc S S' hS hS' A A' j _ (hm j) (hL j)]

end
end XuGap.Sprint19
