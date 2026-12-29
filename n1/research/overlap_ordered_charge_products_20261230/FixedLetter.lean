import CommonAlphabet
import SingleStep

/-!
# Fixed insertions allowed between moving charges
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {g : ℕ → Test} {n : I → ℕ} {B r : I → ℝ} {S : Set (I → Test)}

/-- A fixed local polynomial or a global supercharge. -/
def Static (T : Theory) (Y : Family I T.U.smooth) : Prop :=
  Poly (alphabet T (fixed I)) Y ∨ ∃ q, Y = constOp I (charge T q)

theorem static_safe (h : Inputs T p R g) (sub : fixed I ⊆ S)
    {Y : Family I T.U.smooth} (y : Static T Y) :
    Safe (graph T) f B (alphabet T S) T.Ω Y := by
  rcases y with a|⟨q, rfl⟩
  · exact ⟨Or.inl (widen sub a), Or.inl (widen sub a)⟩
  exact safe_charge h.rules q S (fixed_moderate (h.global_bound q))

theorem current_safe (q : Row) {m : I → ℕ} (hg : g ∘ m ∈ S) :
    Safe (graph T) f B (alphabet T S) T.Ω (fun i => localized T g q (m i)) := by
  have a := alphabet_gen (T := T) (current T q) hg
  exact ⟨Or.inl a, Or.inl a⟩

#print axioms LocalCharge.Static
#print axioms LocalCharge.static_safe
#print axioms LocalCharge.current_safe
end LocalCharge
