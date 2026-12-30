import ConeSymbol
import OddScale
import OddUnit

/-!
# Removing the compact support restriction on a translation symbol
-/
noncomputable section
open scoped ComplexOrder ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace SUSYCone
variable {T : Theory}

open Band PoincareRep OddLocal

theorem tail_bound (T : Theory) (f χ : Test) (c : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    (a : ℝ) (ha : 0 < a) (up : a ≤ 1) (v : T.H) :
    ‖smear T.U (ofSym (f - cut χ f a ha)) v‖ ≤
      a * (SchwartzMap.seminorm ℂ 1 0 f + cost χ f 1 0) * ‖v‖ := by
  apply SUSYCone.sup_bound
  intro p
  rw [symbol_ofSym]
  apply le_trans _ (cut_bound χ f a ha up c 0 0)
  simpa using SchwartzMap.le_seminorm ℂ 0 0 (f - cut χ f a ha) p

theorem add_inv (f g : Test) : ofSym (f+g) = ofSym f + ofSym g := by
  apply symbol_inj
  have h := symbol_sub (ofSym f + ofSym g) (ofSym g)
  simp only [add_sub_cancel_right,symbol_ofSym] at h
  rw [symbol_ofSym]
  ext p
  exact (eq_sub_iff_add_eq.mp (h p))

#print axioms SUSYCone.tail_bound
#print axioms SUSYCone.add_inv
end SUSYCone
