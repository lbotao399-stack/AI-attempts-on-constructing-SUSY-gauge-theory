import Exchange
import FixedLetter
import RadiusMin

/-!
# Enumerate moving positions by slots, allowing repeated charge labels
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {κ : Type} [DecidableEq κ] {g : ℕ → Test} {s S : Finset κ} {j : κ}
  {σ : I → κ → ℕ} {w : List κ} {A G : κ → Family I T.U.smooth}

structure Layout (T : Theory) (g : ℕ → Test) (A G : κ → Family I T.U.smooth)
    (w : List κ) (σ : I → κ → ℕ) (S : Finset κ) : Prop where
  fixedFields : ∀ y ∈ w, Static T (G y)
  moving : ∀ j ∈ S, ∃ q : Row,
    A j = (fun i => localized T g q (σ i j)) ∧ G j = constOp I (charge T q)

theorem Layout.safe (h : Inputs T p R g) (a : Layout T g A G w σ S)
    (sub : s ⊆ S) {B : I → ℝ} {L : Set (I → Test)}
    (containsFixed : fixed I ⊆ L)
    (containsOthers : ∀ y ∈ s, y ≠ j → g ∘ (fun i => σ i y) ∈ L) :
    ∀ y ∈ w, y ≠ j → Safe (graph T) f B (alphabet T L) T.Ω (pick A G s y) := by
  intro y hy diff
  by_cases mem : y ∈ s
  · obtain ⟨q, ha, _⟩ := a.moving y (sub mem)
    rw [pick, if_pos mem, ha]
    exact current_safe q (containsOthers y mem diff)
  rw [pick, if_neg mem]
  exact static_safe h containsFixed (a.fixedFields y hy)

#print axioms LocalCharge.Layout
#print axioms LocalCharge.Layout.safe
end LocalCharge
