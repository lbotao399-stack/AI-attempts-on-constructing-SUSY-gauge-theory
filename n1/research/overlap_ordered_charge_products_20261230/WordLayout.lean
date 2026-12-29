import LocalCore
import EvaluateWord

/-!
# Specialize the tuple argument to one fixed word of local insertions
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {κ : Type} [DecidableEq κ] {g : ℕ → Test} {s S : Finset κ} {j : κ}
  {σ : I → κ → ℕ} {w : List κ} {A G : κ → Family I T.U.smooth}

/-- The local approximant family, indexed by *all* positions. Indices
assigned to fixed insertions are ignored. -/
def movingOp (T : Theory) (g : ℕ → Test) (q : κ → Row) (j : κ) :
    Family (κ → ℕ) T.U.smooth := fun σ => localized T g (q j) (σ j)

def fixedOp (T : Theory) (F : κ → Module.End ℂ T.U.smooth) (q : κ → Row)
    (S : Finset κ) (j : κ) : Family (κ → ℕ) T.U.smooth :=
  constOp _ (if j ∈ S then charge T (q j) else F j)

theorem word_layout {F : κ → Module.End ℂ T.U.smooth}
    (q : κ → Row) (hf : ∀ j ∈ w, j ∉ S → Polynomial T (F j)) :
    Layout T g (movingOp T g q) (fixedOp T F q S) w id S := by
  constructor
  · intro j hj
    by_cases m : j ∈ S
    · exact Or.inr ⟨q j,by rw [fixedOp,if_pos m]⟩
    exact Or.inl (by rw [fixedOp,if_neg m]; exact hf j hj m _)
  exact fun j hj => ⟨q j,rfl,by rw [fixedOp,if_pos hj]⟩

theorem eval_moving (F : κ → Module.End ℂ T.U.smooth) (q : κ → Row)
    (v : T.U.smooth) (s : κ → ℕ) :
    run (movingOp T g q) (fixedOp T F q S) S w v s =
      word (T := T) S w (fun j => localized T g (q j) (s j)) F v := by
  rw [run_word (T := T)]
  simp (config := { contextual := true }) [word,movingOp,fixedOp,constOp]

theorem eval_global (F : κ → Module.End ℂ T.U.smooth) (q : κ → Row)
    (v : T.U.smooth) (s : κ → ℕ) :
    run (movingOp T g q) (fixedOp T F q S) ∅ w v s =
      word (T := T) S w (fun j => charge T (q j)) F v := by
  rw [run_word (T := T)]
  simp [word,fixedOp,constOp]

#print axioms LocalCharge.movingOp
#print axioms LocalCharge.fixedOp
#print axioms LocalCharge.word_layout
#print axioms LocalCharge.eval_moving
#print axioms LocalCharge.eval_global
end LocalCharge
