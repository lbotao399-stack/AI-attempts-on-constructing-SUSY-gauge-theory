import CrossLinks
import PlaneTransfer

/-! # Entries of the two temporal crossing blocks

The forward and backward terms are kept separate. For N = 2 their
supports coincide, but they read different ordered pairs of fine links.
-/

namespace Paper.Reflection
open Matrix YM.CF.Fock
noncomputable section
variable {N : ℕ+}

private theorem cross_step (x y : Lattice N) (h : x + unitStep 3 = y) :
    (y 3).val = (x 3).val + 1 ∨ ((x 3).val + 1 = N.val ∧ (y 3).val = 0) := by
  simp only [← h, Pi.add_apply, unitStep, Pi.single_eq_same, ZMod.val_add,
    ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  by_cases hlt : (x 3).val + 1 < N.val
  · exact Or.inl (Nat.mod_eq_of_lt hlt)
  · have hx := ZMod.val_lt (x 3)
    have he : (x 3).val + 1 = N.val := by omega
    exact Or.inr ⟨he, by rw [he, Nat.mod_self]⟩

private theorem cross_lower_iff (hN : Even N.val) (p q : Component N) :
    ((p ∉ timeSide N ∧ q ∈ timeSide N) ∧ p.1 + unitStep 3 = q.1) ↔
      coarseMirror p.1 = q.1 ∧ (q.1 3).val = 0 := by
  constructor
  · rintro ⟨⟨hp, hq⟩, he⟩
    rw [mem_timeSide] at hp hq
    have ht := cross_step p.1 q.1 he
    have h0 : (q.1 3).val = 0 := by omega
    have hm : coarseMirror q.1 = p.1 := by
      rw [coarseMirror_lower q.1 h0, ← he, add_sub_cancel_right]
    exact ⟨by rw [← hm, coarseMirror_twice], h0⟩
  · rintro ⟨he, h0⟩
    have hq : q ∈ timeSide N := by
      rw [mem_timeSide]
      have hn : 0 < N.val := N.property
      obtain ⟨k, hk⟩ := hN
      omega
    refine ⟨⟨(timeSide_mirror_iff hN p q he.symm).mp hq, hq⟩, ?_⟩
    have hm : p.1 = coarseMirror q.1 := by rw [← he, coarseMirror_twice]
    rw [hm, coarseMirror_lower q.1 h0, sub_add_cancel]

private theorem cross_upper_iff (hN : Even N.val) (p q : Component N) :
    ((p ∉ timeSide N ∧ q ∈ timeSide N) ∧ q.1 + unitStep 3 = p.1) ↔
      coarseMirror p.1 = q.1 ∧ (q.1 3).val = N.val/2 - 1 := by
  constructor
  · rintro ⟨⟨hp, hq⟩, he⟩
    rw [mem_timeSide] at hp hq
    have ht := cross_step q.1 p.1 he
    have h1 : (q.1 3).val = N.val/2 - 1 := by omega
    have hm : coarseMirror q.1 = p.1 := (coarseMirror_upper hN q.1 h1).trans he
    exact ⟨by rw [← hm, coarseMirror_twice], h1⟩
  · rintro ⟨he, h1⟩
    have hq : q ∈ timeSide N := by
      rw [mem_timeSide]
      have hn : 0 < N.val := N.property
      obtain ⟨k, hk⟩ := hN
      omega
    refine ⟨⟨(timeSide_mirror_iff hN p q he.symm).mp hq, hq⟩, ?_⟩
    rw [← coarseMirror_upper hN q.1 h1, ← he, coarseMirror_twice]

private theorem cross_pinch (A : FieldOp N) (p q : Component N) :
    (cutM (timeSide N)ᶜ * A * cutM (timeSide N)) p q =
      if p ∉ timeSide N ∧ q ∈ timeSide N then A p q else 0 := by
  simp only [cutM, Matrix.mul_diagonal, Matrix.diagonal_mul, Finset.mem_compl]
  by_cases hp : p ∈ timeSide N <;> by_cases hq : q ∈ timeSide N <;> simp [hp, hq]

private theorem cross_star_color (u v : SU2) (a b : Fin 3) :
    star (adjoint (u * v⁻¹) b a) = adjoint (v * u⁻¹) a b := by
  have hi : star (adjoint (u * v⁻¹)) = adjoint ((u * v⁻¹)⁻¹) :=
    congrArg Subtype.val (map_inv adjointHom (u * v⁻¹)).symm
  rw [← Matrix.star_apply, hi, _root_.mul_inv_rev, inv_inv]

theorem cross_lower_entry (cut : Lattice N) (hN : Even N.val)
    (G X Y : GaugeField (N*2)) (p q : Component N) :
    let P := cutM (timeSide N)
    let Q := cutM (timeSide N)ᶜ
    let T := hopping cut (fermionLinks (splice G X Y)) 3
    (Q*T*P) p q = if coarseMirror p.1 = q.1 ∧ (q.1 3).val = 0 then
      (if (q.1 - unitStep 3 : Lattice N) 3 = cut 3 then (-1 : ℂ) else 1) *
        ((1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 *
          adjoint ((Y (fineSite q.1 - unitStep 3,3))⁻¹ *
            X (fineSite q.1 - unitStep 3,3)) p.2.2 q.2.2)
      else 0 := by
  dsimp only
  simp only [cross_pinch, hopping, Matrix.of_apply, ← ite_and, cross_lower_iff hN p q]
  by_cases h : coarseMirror p.1 = q.1 ∧ (q.1 3).val = 0
  · simp only [if_pos h]
    have hp : p.1 = q.1 - unitStep 3 := by
      rw [← coarseMirror_lower q.1 h.2, ← h.1, coarseMirror_twice]
    rw [hp, fermionLinks_lower G X Y q.1 h.2]
  · simp only [if_neg h]

theorem cross_upper_entry (cut : Lattice N) (hN : Even N.val)
    (G X Y : GaugeField (N*2)) (p q : Component N) :
    let P := cutM (timeSide N)
    let Q := cutM (timeSide N)ᶜ
    let T := hopping cut (fermionLinks (splice G X Y)) 3
    (Q*star T*P) p q = if coarseMirror p.1 = q.1 ∧ (q.1 3).val = N.val/2 - 1 then
      (if q.1 3 = cut 3 then (-1 : ℂ) else 1) *
        ((1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 *
          adjoint (Y (fineSite q.1,3) * (X (fineSite q.1,3))⁻¹) p.2.2 q.2.2)
      else 0 := by
  dsimp only
  simp only [cross_pinch, Matrix.star_apply, hopping, Matrix.of_apply,
    apply_ite star, star_zero, ← ite_and, cross_upper_iff hN p q]
  by_cases h : coarseMirror p.1 = q.1 ∧ (q.1 3).val = N.val/2 - 1
  · simp only [if_pos h]
    have hs : star ((1 : Matrix (Fin 4) (Fin 4) ℂ) q.2.1 p.2.1) =
        (1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 := by
      rw [← Matrix.star_apply, star_one]
    have ht : star (if q.1 3 = cut 3 then (-1 : ℂ) else 1) =
        (if q.1 3 = cut 3 then (-1 : ℂ) else 1) := by split <;> simp
    rw [fermionLinks_upper G X Y hN q.1 h.2, star_mul', star_mul', ht, hs, cross_star_color]
  · simp only [if_neg h]

end
end Paper.Reflection
