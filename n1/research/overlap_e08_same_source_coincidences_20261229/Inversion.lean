import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CoincidentSource
set_option maxHeartbeats 1000000

open Finset

variable {ι R E : Type*} [CommRing R] [AddCommGroup E]

/-- The factors live in the combined-even source algebra. Their products
    already include the sign from sorting exterior letters. -/
def insertAll (B : Finset ι) (block : ι → R) : R := ∏ b ∈ B, (1 + block b)

def deleteAll (B : Finset ι) (block : ι → R) : R := ∏ b ∈ B, (1 - block b)

theorem inverse_incident (B : Finset ι) (block : ι → R)
    (sq : ∀ b ∈ B, block b ^ 2 = 0) :
    deleteAll B block * insertAll B block = 1 := by
  unfold deleteAll insertAll
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i hi
  calc
    _ = 1 - block i ^ 2 := by ring
    _ = 1 := by rw [sq i hi, sub_zero]

/-- No multiplicative property of a measured reading is needed. -/
theorem measured_inverse (B : Finset ι) (block : ι → R)
    (sq : ∀ b ∈ B, block b ^ 2 = 0) (raw : R) (read : R →+ E) :
    read (deleteAll B block * (insertAll B block * raw)) = read raw := by
  rw [← mul_assoc, inverse_incident B block sq, one_mul]

theorem all_corrections (B : Finset ι) (block : ι → R)
    (sq : ∀ b ∈ B, block b ^ 2 = 0) (raw : R) (read : R →+ E) :
    read raw = ∑ s ∈ B.powerset,
      read ((∏ b ∈ s, -block b) * (insertAll B block * raw)) := by
  have h : deleteAll B block = ∑ s ∈ B.powerset, ∏ b ∈ s, -block b := by
    simpa [deleteAll, sub_eq_add_neg, add_comm] using
      (prod_one_add (s := B) (f := fun i => -block i))
  calc
    _ = read (deleteAll B block * (insertAll B block * raw)) :=
      (measured_inverse B block sq raw read).symm
    _ = _ := by rw [h, sum_mul, map_sum]

theorem no_shared_label [DecidableEq ι] (s : Finset ι) (u v : ι)
    (hu : u ∈ s) (hv : v ∈ s) (hne : u ≠ v)
    (block : ι → R) (hit : block u * block v = 0) :
    (∏ i ∈ s, -block i) = 0 := by
  have hv' : v ∈ s.erase u := mem_erase.mpr ⟨hne.symm,hv⟩
  rw [← mul_prod_erase s (fun i => -block i) hu,
      ← mul_prod_erase (s.erase u) (fun i => -block i) hv',
      ← mul_assoc, neg_mul_neg, hit, zero_mul]

/-- Killing a measured source or deleting a physical label commutes
    with restriction when exactly the discarded blocks vanish. -/
theorem no_new_terms (A B : Finset ι) (block : ι → R)
    (h : A ⊆ B) (killed : ∀ b ∈ B, b ∉ A → block b = 0) :
    insertAll A block = insertAll B block := by
  exact prod_subset h (fun i hi hi' => by rw [killed i hi hi', add_zero])

theorem restrict_map {S : Type*} [CommRing S] (φ : R →+* S)
    (A B : Finset ι) (block : ι → R) (h : A ⊆ B)
    (killed : ∀ b ∈ B, b ∉ A → φ (block b) = 0) :
    φ (insertAll B block) = insertAll A (φ ∘ block) := by
  have eq := no_new_terms A B (φ ∘ block) h killed
  rw [eq]
  simp [insertAll]

#print axioms Overlap.CoincidentSource.insertAll
#print axioms Overlap.CoincidentSource.deleteAll
#print axioms Overlap.CoincidentSource.inverse_incident
#print axioms Overlap.CoincidentSource.measured_inverse
#print axioms Overlap.CoincidentSource.all_corrections
#print axioms Overlap.CoincidentSource.no_shared_label
#print axioms Overlap.CoincidentSource.no_new_terms
#print axioms Overlap.CoincidentSource.restrict_map

end Overlap.CoincidentSource
