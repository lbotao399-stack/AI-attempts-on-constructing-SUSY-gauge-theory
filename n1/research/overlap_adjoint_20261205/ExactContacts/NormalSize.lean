import ExactContacts.Normal

/-! # Exact slack in the word-coefficient norm at each weight -/

noncomputable section
open LatticeGap LatticeDag.Symmetry SectorGap.LocalOrder SectorGap.LocalOrder.Jets
namespace ExactContacts

variable {k : ℕ} {P Q : Raw}

theorem Normal.pythagoras (p : Normal k P) (q : Q ∈ Jets.slice k)
    (a : classicalZero.mkQ Q = classicalZero.mkQ P) :
    sizeSq k Q = sizeSq k P + sizeSq k (Q-P) := by
  have d : Q-P ∈ nulls k := ⟨sub_mem q p.inside,(Submodule.Quotient.eq classicalZero).mp a⟩
  have t := size_add k P d.1
  rw [p.perp _ d,Complex.zero_re,mul_zero,add_zero,add_sub_cancel] at t
  exact t

theorem Normal.strict (p : Normal k P) (q : Q ∈ Jets.slice k)
    (a : classicalZero.mkQ Q = classicalZero.mkQ P) (h : Q ≠ P) :
    sizeSq k P < sizeSq k Q := by
  rw [p.pythagoras q a]
  exact lt_add_of_pos_right _ (size_positive (sub_mem q p.inside) (sub_ne_zero.mpr h))

theorem Normal.zero_of_null (p : Normal k P) (h : P ∈ classicalZero) : P = 0 :=
  p.unique (.zero _) (by rwa [sub_zero])

theorem normal_zero {P : Raw} (p : P ∈ SectorGap.LocalOrder.Jets.level k) (h : P ∈ classicalZero) :
    normalRows P = 0 := by
  apply (normal_level p).zero_of_null
  have e : classicalZero.mkQ P = 0 := (Submodule.Quotient.mk_eq_zero _).mpr h
  exact (Submodule.Quotient.mk_eq_zero _).mp ((normal_class P).trans e)

def normalReduction : Reduction :=
  ⟨normalRows,fun l => (normal_word l).1.inside,
    fun u P => normal_action (stable_turn u) P,normal_class⟩

theorem normal_polynomial (h : P ∈ polyDim k) :
    normalRows P ∈ polyDim k ⊓ Wick.groupedSpace := normalReduction.polynomial h

end ExactContacts
