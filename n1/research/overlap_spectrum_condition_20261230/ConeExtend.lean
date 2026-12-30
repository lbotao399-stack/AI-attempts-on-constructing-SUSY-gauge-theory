import ConeTail

/-!
# A bound on all compact multipliers suffices for unrestricted Schwartz symbols
-/
noncomputable section
open scoped ComplexOrder ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace SUSYCone
variable {T : Theory}

open Band PoincareRep OddLocal Set

theorem remove_tail (T : Theory) (S : Set E4)
    (h : ∀ f : Test, HasCompactSupport f → Disjoint (tsupport f) S →
      ∀ v, smear T.U (ofSym f) v = 0) : T.U.SpectrumIn S := by
  intro g dg v
  let f := sym g
  have i : Disjoint (tsupport f) S := by
    rw [show ⇑f = symbol g from coe_sym g]
    exact dg
  change smear T.U g v = 0
  rw [← ofSym_sym g]
  change smear T.U (ofSym f) v = 0
  obtain ⟨χ,k,c⟩ := unit_cut
  let B := (SchwartzMap.seminorm ℂ 1 0 f + cost χ f 1 0) * ‖v‖
  by_contra nz
  have p := norm_pos_iff.mpr nz
  let a := min 1 (‖smear T.U (ofSym f) v‖ / (|B| + 1))
  have ha : 0 < a := by unfold a; positivity
  let b := cut χ f a ha
  have e : smear T.U (ofSym b) v = 0 :=
    h b (cut_compact χ f a ha k) (i.mono_left (cut_support χ f a ha)) v
  have eq : smear T.U (ofSym (f - b)) v = smear T.U (ofSym f) v := by
    have g' := smear_add T.U (ofSym (f-b)) (ofSym b) v
    rw [← add_inv, sub_add_cancel,e,add_zero] at g'
    exact g'.symm
  have u : a * (|B|+1) ≤ ‖smear T.U (ofSym f) v‖ :=
    (le_div_iff₀ (by positivity : 0 < |B|+1)).mp (min_le_right _ _)
  have j := tail_bound T f χ c a ha (min_le_left _ _) v
  rw [eq,mul_assoc] at j
  exact (not_lt_of_ge (u.trans j)) (mul_lt_mul_of_pos_left (by linarith [le_abs_self B] : B < |B|+1) ha)

#print axioms SUSYCone.remove_tail
end SUSYCone
