import TargetBareClover.Selective
import TargetLabelMotion.Basis

/-! The symmetric ambiguity cancels in the bare polynomials before applying any functional. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open TargetLabelMotion

def exchange : Equiv.Perm Field where
  toFun
    | .bilinear b => .bilinear b
    | .strength i j α => .strength j i α
  invFun
    | .bilinear b => .bilinear b
    | .strength i j α => .strength j i α
  left_inv l := by cases l <;> rfl
  right_inv l := by cases l <;> rfl

theorem neg_fixed {V : Type} [AddCommGroup V] [Module ℂ V] {x : V} (h : -x = x) :
    x = 0 := by
  apply (smul_eq_zero.mp (show (2 : ℂ) • x = 0 from ?_)).resolve_left (by norm_num)
  rw [two_smul]
  exact neg_eq_iff_add_eq_zero.mp h

theorem cancel_total {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    (σ : Equiv.Perm ι) (f : ι → V) (e : ∀ l, f (σ l) = -f l) :
    ∑ l, f l = 0 := by
  have d := Equiv.sum_comp σ f
  simp only [e,Finset.sum_neg_distrib] at d
  exact neg_fixed d

theorem cancel {u : Field → ℂ} (h : symmetric u) :
    reference u = 0 := by
  let f (l : Field) := u l • centered l
  have e (l : Field) : f (exchange l) = -f l := by
    cases l with
    | bilinear b =>
      change u (.bilinear b) • _ = -(u (.bilinear b) • _)
      simp only [h.1 b,zero_smul,neg_zero]
    | strength i j α =>
      change u (.strength j i α) • strength j i α =
        -(u (.strength i j α) • strength i j α)
      rw [h.2 j i α,strength_swap i j,smul_neg]
  rw [reference_apply]
  exact cancel_total exchange f e

theorem via_basis (u : Field → ℂ) :
    reference u = ∑ l : Index, reduce u l • centered l.val := by
  have e := cancel (remainder u)
  rw [map_sub,sub_eq_zero] at e
  rw [e,expand]
  simp only [map_sum,map_smul,unit,reference_single]

end
end TargetBareClover

#print axioms TargetBareClover.exchange
#print axioms TargetBareClover.neg_fixed
#print axioms TargetBareClover.cancel_total
#print axioms TargetBareClover.cancel
#print axioms TargetBareClover.via_basis
