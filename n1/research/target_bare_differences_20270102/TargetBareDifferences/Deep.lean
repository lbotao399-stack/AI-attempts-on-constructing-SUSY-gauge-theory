import TargetBareDifferences.Depth
import TargetBareDifferences.Substitution

/-! The depth split on links and its covariance on both signs of a column. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

open Classical

def fetch (k : ℕ) (U : Links) : Links := fun e => U (atDepth k e)

def deposit (k : ℕ) (U : Links) : Links :=
  fun e => if h : e ∈ depthSet k then U h.choose else 1

def clear (k : ℕ) (U : Links) : Links :=
  fun e => if e ∈ depthSet k then 1 else U e

theorem wires_fetch (k : ℕ) : Wires (fetch k) :=
  fun e => .inl ⟨atDepth k e,fun _ => rfl⟩

theorem writes_at (k : ℕ) (U : Links) (e : Edge) :
    deposit k U (atDepth k e) = U e := by
  have h : atDepth k e ∈ depthSet k := ⟨e,rfl⟩
  rw [deposit, dif_pos h, deep_injective k h.choose_spec]

theorem writes_out (k : ℕ) (U : Links) {e : Edge} (h : e ∉ depthSet k) :
    deposit k U e = 1 := dif_neg h

theorem wires_deposit (k : ℕ) : Wires (deposit k) := by
  intro e
  by_cases h : e ∈ depthSet k
  · obtain ⟨d,rfl⟩ := h
    exact .inl ⟨d, fun U => writes_at k U d⟩
  · exact .inr ⟨1, fun U => writes_out k U h⟩

theorem wires_clear (k : ℕ) : Wires (clear k) := by
  intro e
  by_cases h : e ∈ depthSet k
  · exact .inr ⟨1, fun _ => if_pos h⟩
  · exact .inl ⟨e, fun _ => if_neg h⟩

theorem fetch_deposit (k : ℕ) (U : Links) : fetch k (deposit k U) = U :=
  funext (writes_at k U)

theorem fetch_clear (k : ℕ) (U : Links) : fetch k (clear k U) = fun _ => 1 :=
  funext fun e => if_pos (show atDepth k e ∈ depthSet k from ⟨e,rfl⟩)

variable {M : Mat} {U V : Links}

theorem fetch_pull (g : Frame M) (h : PulledBack M U V) (k : ℕ) :
    PulledBack M (fetch k U) (fetch k V) := by
  rw [read_pull g] at h ⊢
  intro e
  have a := h (atDepth k e)
  rw [deep_moved, deep_axis] at a
  exact a

theorem clear_pull (g : Frame M) (h : PulledBack M U V) (k : ℕ) :
    PulledBack M (clear k U) (clear k V) := by
  rw [read_pull g] at h ⊢
  intro e
  simp only [clear, h e, deep_rotated]
  split_ifs <;> simp

theorem deposit_pull (g : Frame M) (h : PulledBack M U V) (k : ℕ) :
    PulledBack M (deposit k U) (deposit k V) := by
  rw [read_pull g] at h ⊢
  intro e
  by_cases a : e ∈ depthSet k
  · obtain ⟨d,rfl⟩ := a
    rw [writes_at, deep_moved, writes_at, deep_axis, h d]
  · rw [writes_out _ _ a, writes_out _ _ (mt (deep_rotated g k e).mp a)]
    simp

end
end TargetBareDifferences

#print axioms TargetBareDifferences.fetch
#print axioms TargetBareDifferences.deposit
#print axioms TargetBareDifferences.clear
#print axioms TargetBareDifferences.wires_fetch
#print axioms TargetBareDifferences.writes_at
#print axioms TargetBareDifferences.writes_out
#print axioms TargetBareDifferences.wires_deposit
#print axioms TargetBareDifferences.wires_clear
#print axioms TargetBareDifferences.fetch_deposit
#print axioms TargetBareDifferences.fetch_clear
#print axioms TargetBareDifferences.fetch_pull
#print axioms TargetBareDifferences.clear_pull
#print axioms TargetBareDifferences.deposit_pull
