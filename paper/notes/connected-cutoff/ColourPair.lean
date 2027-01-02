import ShearPair
import ShearSupport
import SigmaSites

/-! # Mass insertions by site, chirality and colour

Ordering the lower spins as 3,2 absorbs the minus sign in the signed pair.
Both charge conjugation matrix entries in the contractions are then -1. -/
set_option maxRecDepth 4500
set_option maxHeartbeats 650000
namespace Paper.Occupied
open Matrix
noncomputable section
variable {N : ℕ+}

def colourLeft (p : (Lattice N × Bool) × Fin 3) : Component N :=
  (p.1.1, if p.1.2 then 0 else 3, p.2)

def colourRight (p : (Lattice N × Bool) × Fin 3) : Component N :=
  (p.1.1, if p.1.2 then 1 else 2, p.2)

def colourPair (p : (Lattice N × Bool) × Fin 3) : Grassmann N :=
  gluino (colourLeft p) * gluino (colourRight p)

theorem signedPair_colours (s : Lattice N × Bool) :
    signedPair s = ∑ a : Fin 3, colourPair (s,a) := by
  obtain ⟨x,u⟩ := s
  cases u
  · simp only [signedPair,colourPair,colourLeft,colourRight,if_false,Bool.false_eq_true,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => (gen_swap (x,3,a) (x,2,a)).symm
  · rfl

theorem colourPair_square (p : (Lattice N × Bool) × Fin 3) :
    colourPair p * colourPair p = 0 := by
  let a := colourLeft p
  let b := colourRight p
  change (gen a * gen b) * (gen a * gen b) = 0
  rw [mul_assoc,← mul_assoc (gen b),gen_swap b a,neg_mul,mul_neg,
    mul_assoc,gen_sq,mul_zero,mul_zero,neg_zero]

theorem colourPair_even (p : (Lattice N × Bool) × Fin 3) :
    subst (-1 : FieldOp N) (colourPair p) = colourPair p := by
  have hn (r : Component N) : subst (-1 : FieldOp N) (gluino r) = -gluino r := by
    change subst _ (gen r) = -gen r
    rw [subst_gen]
    simp [Matrix.one_apply]
  rw [colourPair,map_mul,hn,hn,neg_mul_neg]

theorem colourPair_commute (p : (Lattice N × Bool) × Fin 3) (Y : Grassmann N) :
    Y * colourPair p = colourPair p * Y :=
  Subalgebra.mem_center_iff.mp (central_of_even (colourPair_even p)) Y

theorem colour_sub_commute (p : (Lattice N × Bool) × Fin 3) (Y : Grassmann N) :
    Y * (colourPair p - 1) = (colourPair p - 1) * Y := by
  rw [mul_sub,sub_mul,colourPair_commute,mul_one,one_mul]

theorem colour_second_commute (p : (Lattice N × Bool) × Fin 3)
    (Y : Grass (Component N ⊕ Component N)) :
    Y * subst second (colourPair p - 1) = subst second (colourPair p - 1) * Y := by
  have he : subst (-1 : FieldOp N) (colourPair p - 1) = colourPair p - 1 := by
    rw [map_sub,map_one,colourPair_even]
  refine Subalgebra.mem_center_iff.mp (central_of_even ?_) Y
  have h := congrArg (subst second) he
  rw [subst_comp,Matrix.neg_mul,Matrix.one_mul] at h
  rw [subst_comp,Matrix.mul_neg,Matrix.mul_one]
  exact h

private def colourOf (r : Component N) : (Lattice N × Bool) × Fin 3 :=
  ((r.1,decide (r.2.1.val < 2)),r.2.2)

private theorem left_colour (p : (Lattice N × Bool) × Fin 3) : colourOf (colourLeft p) = p := by
  obtain ⟨⟨x,u⟩,a⟩ := p
  cases u <;> rfl

private theorem right_colour (p : (Lattice N × Bool) × Fin 3) : colourOf (colourRight p) = p := by
  obtain ⟨⟨x,u⟩,a⟩ := p
  cases u <;> rfl

private theorem charge_colour {p q : Component N} (h : onSpin chargeConj p q ≠ 0) :
    colourOf p = colourOf q := by
  obtain ⟨x,i,a⟩ := p
  obtain ⟨y,j,b⟩ := q
  have ht : x = y := by by_contra e; exact h (by simp [onSpin,e])
  have hu : a = b := by by_contra e; exact h (by simp [onSpin,e,Matrix.one_apply])
  subst y b
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h (by simp [onSpin,chargeConj])).elim

theorem charge_colour_entry (p : (Lattice N × Bool) × Fin 3) :
    onSpin chargeConj (colourRight p) (colourLeft p) = -1 := by
  obtain ⟨⟨x,u⟩,a⟩ := p
  cases u <;> simp [colourRight,colourLeft,onSpin,chargeConj]

private theorem shear_append_component {p q : Component N} (h : colourOf p ≠ colourOf q)
    {Y : Grass (Component N ⊕ Component N)} (hY : deriv (Sum.inl p) Y = 0) :
    deriv (Sum.inl p) (Y * subst shear (subst first (gluino q))) = 0 := by
  have hn : (Sum.inl p : Component N ⊕ Component N) ≠ Sum.inl q :=
    fun e => h (congrArg colourOf (Sum.inl_injective e))
  rw [shear_gluino,mul_add,map_add,deriv_gen,if_neg hn,deriv_gen,if_neg (by simp),
    hY,zero_mul,zero_mul,sub_zero,add_zero]

private theorem shear_colour_deriv (v : List ((Lattice N × Bool) × Fin 3))
    (R : Grassmann N) (r : Component N) (hn : colourOf r ∉ v) :
    deriv (Sum.inl r) (subst second R * subst shear (subst first (v.map colourPair).prod)) = 0 := by
  induction v using List.reverseRecOn with
  | nil => rw [List.map_nil,List.prod_nil,map_one,map_one,mul_one,deriv_second_zero]
  | append_singleton v p ih =>
    rw [List.mem_append,not_or,List.mem_singleton] at hn
    rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
      map_mul (subst first),map_mul (subst shear),← mul_assoc,colourPair,
      map_mul (subst first),map_mul (subst shear),← mul_assoc]
    exact shear_append_component (by rw [right_colour]; exact hn.2)
      (shear_append_component (by rw [left_colour]; exact hn.2) (ih hn.1))

theorem shear_colour_last (B : FieldOp N) (v : List ((Lattice N × Bool) × Fin 3))
    (R : Grassmann N) (p : (Lattice N × Bool) × Fin 3) (hn : p ∉ v) :
    let Y := subst second R * subst shear (subst first (v.map colourPair).prod)
    berezinOn (gaussianOn (fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B) *
      (Y * subst shear (subst first (colourPair p)))) =
    berezinOn (gaussianOn (fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B) *
      (Y * subst second (colourPair p - 1))) := by
  intro Y
  have h (q : Component N) (hq : colourOf q = p) (r : Component N)
      (hr : onSpin chargeConj q r ≠ 0) : deriv (Sum.inl r) Y = 0 :=
    shear_colour_deriv v R r (by rw [← charge_colour hr,hq]; exact hn)
  rw [map_sub,map_one,mul_sub,mul_one,mul_sub,map_sub,colourPair,
    map_mul (subst first),map_mul (subst shear),shear_gluino,shear_gluino,
    map_mul (subst second),second_gluino,second_gluino,
    pair_average_left charge_transpose field_square Y (colourLeft p) (colourRight p)
      (h _ (left_colour p)) (h _ (right_colour p)),charge_colour_entry,neg_one_mul,sub_eq_add_neg]

end
end Paper.Occupied
