import TargetThinAnnihilator.AllPieces
import TargetThinAnnihilator.Incidence

/-! If every input avoids the other marked regions, all the original factors survive in their original order. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
variable {α : Type*} (S : α → List n) (F : α → Grass n)
def separatePieces : List α → Prop
  | [] => True
  | i :: w => freeOf (region S w) (F i) ∧ (∀ j ∈ w, freeOf (S i) (F j)) ∧ separatePieces w

theorem excise_prod {s : List n} {w : List α}
    (h : ∀ i ∈ w, freeOf s (F i)) :
    excise s (w.map F).prod = (w.map F).prod := by
  induction w with
  | nil => exact excise_one s
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, excise_mul, excise_free (h i List.mem_cons_self),
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem clean {w : List α} (h : separatePieces S F w) :
    clipped S F w = (w.map F).prod := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [separatePieces] at h
    rw [clipped, ih h.2.2, excise_free h.1, excise_prod F h.2.1, List.map_cons, List.prod_cons]

theorem separated_formula {w : List α} (M : Matrix n n ℂ) {L R : Grass n}
    (h : separatePieces S F w) (hL : freeOf (region S w) L) (hR : freeOf (region S w) R) :
    berezinOn (gaussianOn M * (L * (processed S F M w * R))) =
      berezinOn (gaussianOn (mask S w M) * (L * ((w.map F).prod * R))) := by
  rw [together, excise_free hL, excise_free hR, clean S F h]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.separatePieces
#print axioms TargetThinAnnihilator.excise_prod
#print axioms TargetThinAnnihilator.clean
#print axioms TargetThinAnnihilator.separated_formula
