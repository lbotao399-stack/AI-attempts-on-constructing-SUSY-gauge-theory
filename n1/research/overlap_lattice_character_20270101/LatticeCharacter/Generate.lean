import LatticeCharacter.Shears

/-! Elementary row operations generate both copies of the spin group. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib LatticeGap
open scoped ComplexConjugate Matrix
namespace LatticeCharacter

theorem diagonal_word (a : ℂˣ) : Sl2.dg a =
    Sl2.up (a : ℂ) * Sl2.lo (-((a⁻¹ : ℂˣ) : ℂ)) * Sl2.up (a : ℂ) * Sl2.wl := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Sl2.dg,Sl2.up,Sl2.lo,Sl2.wl,Matrix.mul_apply,Fin.sum_univ_two]

theorem weyl_word : Sl2.wl = Sl2.up (-1) * Sl2.lo 1 * Sl2.up (-1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Sl2.wl,Sl2.up,Sl2.lo,Matrix.mul_apply,Fin.sum_univ_two]

theorem generate {P : SL2 → Prop} (hm : ∀ A B, P A → P B → P (A * B))
    (hs : ∀ b z, P (shear b z)) (A : SL2) : P A := by
  have u (z) : P (Sl2.up z) := hs true z
  have l (z) : P (Sl2.lo z) := hs false z
  have w : P Sl2.wl := by
    rw [weyl_word]
    exact hm _ _ (hm _ _ (u _) (l _)) (u _)
  have d (a) : P (Sl2.dg a) := by
    rw [diagonal_word]
    exact hm _ _ (hm _ _ (hm _ _ (u _) (l _)) (u _)) w
  have pivot (B : SL2) (n : B.1 0 0 ≠ 0) : P B := by
    exact (Sl2.split B (Units.mk0 _ n) rfl).symm ▸ hm _ _ (l _) (hm _ _ (d _) (u _))
  by_cases a : A.1 0 0 = 0
  · have c : A.1 1 0 ≠ 0 := by
      intro e
      have h := A.2
      rw [Matrix.det_fin_two,a,e,zero_mul,mul_zero,sub_zero] at h
      exact zero_ne_one h
    have v : (Sl2.up 1 * A).1 0 0 ≠ 0 := by
      change ((Sl2.up 1).1 * A.1) 0 0 ≠ 0
      simpa [Matrix.mul_apply,Fin.sum_univ_two,Sl2.up,a] using c
    have eq : shear true (-1) * (shear true 1 * A) = A := by
      rw [← mul_assoc,← shear_add,neg_add_cancel,shear_zero,one_mul]
    exact eq ▸ hm _ _ (hs true (-1)) (pivot _ v)
  · exact pivot A a

end LatticeCharacter

#print axioms LatticeCharacter.diagonal_word
#print axioms LatticeCharacter.weyl_word
#print axioms LatticeCharacter.generate
