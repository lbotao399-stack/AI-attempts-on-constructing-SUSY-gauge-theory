import SlotPattern

/-!
# Evaluate an ordered family product at one tuple
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {κ : Type} [DecidableEq κ] {g : ℕ → Test} {s S : Finset κ} {j : κ}
  {σ : I → κ → ℕ} {w : List κ} {A G : κ → Family I T.U.smooth}

def word (S : Finset κ) (w : List κ) (L F : κ → Module.End ℂ T.U.smooth) :=
  (w.map fun y => if y ∈ S then L y else F y).prod

theorem run_word (A G : κ → Family I T.U.smooth) (S : Finset κ)
    (w : List κ) (v : T.U.smooth) (i : I) :
    run A G S w v i = word (T := T) S w (fun j => A j i) (fun j => G j i) v := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [run_cons, ih]
    simp only [word, List.map_cons, List.prod_cons, Module.End.mul_apply]
    by_cases a : j ∈ S <;> simp [pick, a]

#print axioms LocalCharge.word
#print axioms LocalCharge.run_word
end LocalCharge
