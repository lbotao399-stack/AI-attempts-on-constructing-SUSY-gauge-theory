import TargetThinAnnihilator.Tame
import TargetThinAnnihilator.Defect

/-! Take the two products in the supplied order, at the same field and before vacuum normalization. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
variable {α : Type*} (t : α → ℕ) (x : α → Lattice N)
    (F : α → Observable N) (w : List α) (L R : Observable N)

def originalProduct : Observable N :=
  fun U => L U * ((w.map fun a => F a U).prod * R U)

def reducedProduct : Observable N :=
  fun U => L U * (processed (balls t x) (fun a => F a U) (charge N * dirac U) w * R U)

theorem tame_word (hF : ∀ a ∈ w, Tame (F a)) :
    Tame (fun U => (w.map fun a => F a U).prod) := by
  induction w with
  | nil => exact tame_const _
  | cons a w ih =>
    exact (hF a List.mem_cons_self).mul (ih (fun b hb => hF b (.tail _ hb)))

theorem tame_original (hF : ∀ a ∈ w, Tame (F a)) (hL : Tame L) (hR : Tame R) :
    Tame (originalProduct F w L R) := hL.mul ((tame_word F w hF).mul hR)

theorem tame_reduced (hF : ∀ a ∈ w, Tame (F a)) (hL : Tame L) (hR : Tame R) :
    Tame (reducedProduct t x F w L R) :=
  tame_original (fun a U => residue (t a) (x a) U (F a U)) w L R
    (fun a ha => tame_residue (hF a ha) _ _) hL hR

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.originalProduct
#print axioms TargetThinAnnihilator.reducedProduct
#print axioms TargetThinAnnihilator.tame_word
#print axioms TargetThinAnnihilator.tame_original
#print axioms TargetThinAnnihilator.tame_reduced
