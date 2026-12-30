import PairedWords.MoveOrder

/-! Support in the site variable of a fermion word. Gauge dependence is unrestricted here. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {S T : Set (Site n)}

def confined (S : Set (Site n)) (l : List (Slot n)) : Prop := ∀ i ∈ l, i.1 ∈ S

def localized (S : Set (Site n)) : Submodule ℂ (Obs n) :=
  Submodule.span ℂ {x | ∃ l, confined S l ∧ mon l = x}

omit [NeZero n] in
theorem local_single {l : List (Slot n)} (h : confined S l) : mon l ∈ localized S :=
  Submodule.subset_span ⟨l,h,rfl⟩

theorem local_one (S : Set (Site n)) : (1 : Obs n) ∈ localized S := by
  rw [← mon_nil]
  exact local_single (by simp [confined])

theorem local_scalar (S : Set (Site n)) (z : ℂ) : algebraMap ℂ (Obs n) z ∈ localized S := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (local_one S)

theorem local_slot {i : Slot n} (h : i.1 ∈ S) : FreeAlgebra.ι ℂ i ∈ localized S := by
  simpa only [mon_cons,mon_nil,mul_one] using
    (local_single (S := S) (l := [i]) (by simpa [confined] using h))

omit [NeZero n] in
theorem local_raise (h : S ⊆ T) : localized S ≤ localized T := by
  apply Submodule.span_le.mpr
  rintro p ⟨l,hl,rfl⟩
  exact local_single (fun i hi => h (hl i hi))

theorem local_product {P Q : Obs n} (hp : P ∈ localized S) (hq : Q ∈ localized S) :
    P * Q ∈ localized S := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨l,hl,rfl⟩ := h
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨r,hr,rfl⟩ := hq
      rw [← mon_append]
      exact local_single fun i hi => (List.mem_append.mp hi).elim (hl i) (hr i)
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
    | smul c x _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a
  | zero => simp
  | add x y _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | smul c x _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ a

#print axioms PairedWords.confined
#print axioms PairedWords.localized
#print axioms PairedWords.local_single
#print axioms PairedWords.local_one
#print axioms PairedWords.local_scalar
#print axioms PairedWords.local_slot
#print axioms PairedWords.local_raise
#print axioms PairedWords.local_product

end PairedWords
end
