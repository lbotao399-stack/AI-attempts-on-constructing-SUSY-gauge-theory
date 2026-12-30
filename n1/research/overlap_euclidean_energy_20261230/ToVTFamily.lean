import ToVTTensor
import ToVTShift

/-! Compactness gives one starting index for all centers in the original support. -/
noncomputable section
open Set Filter Topology MeasureTheory
open GoT GoT.Deriv
namespace OSInsertion

theorem family {n : ℕ} {D C : Set (Fin n → E4)} (k : IsCompact D) (c : D ⊆ interior C) :
    ∃ f : (Fin n → E4) → Fin n → ℕ → Test,
      (∀ x i, ShrinksTo (x i) (f x i)) ∧
      (∀ j, Continuous (fun xy : (Fin n → E4) × (Fin n → E4) =>
        tensor (fun i => f xy.1 i j) xy.2)) ∧
      ∀ x ∈ D, (∀ j, Ordinary C (fun i => f x i j)) ∧
        Localized C x (fun j => tensor (fun i => f x i j)) := by
  obtain ⟨δ,d,h⟩ := k.exists_thickening_subset_open isOpen_interior c
  obtain ⟨N,l⟩ := exists_nat_one_div_lt d
  obtain ⟨e,s⟩ := exists_shrinks 0
  let f := fun (x : Fin n → E4) i (j : ℕ) => tr (x i) (e (N+j))
  have shrink (x : Fin n → E4) (i : Fin n) : ShrinksTo (x i) (f x i) :=
    shift_shrinks s _ _
  refine ⟨f,shrink,fun j => joint_tensor _,?_⟩
  intro x hx
  have ord (j : ℕ) : Ordinary C (fun i => f x i j) := by
    constructor
    · intro i
      have a := shrink x i j
      exact ⟨(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) a.2.2,
        a.1,a.2.1⟩
    intro y hy
    have near := tensor_near (x := x) (δ := 1 / (((N+j : ℕ) : ℝ)+1)) (by positivity)
      (fun i => shift_support s (x i) (N+j)) hy
    have v : dist y x < δ := near.trans_lt ((radius_le (Nat.le_add_right N j)).trans_lt l)
    exact interior_subset (h (Metric.mem_thickening_iff.mpr ⟨x,hx,v⟩))
  exact ⟨ord,shrinking_tensor (interior_subset (c hx)) (shrink x) ord⟩

#print axioms OSInsertion.family
end OSInsertion
