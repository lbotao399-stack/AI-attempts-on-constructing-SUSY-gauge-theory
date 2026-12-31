import OrderedIndex.Reynolds

/-! On an eigenlabel the projection keeps the full coefficient or deletes it. This also controls the bound with its original constant. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open LatticeGap LatticeDag.Symmetry LatticeCharacter
namespace OrderedIndex

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)
    {V : Label} {z : ℂ} (γ : List (Fin 4)) (l : List Factor)

theorem keep_conjugate (hz : Root z) (e : lQuarter V = z • V) (a : weight l = z) :
    coeffL l ((conjugate R).ren i N V γ) = coeffL l (R.ren i N V γ) := by
  rw [conjugate_ren, coeff_quarter, a]
  simp only [e, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [show ∀ b : ℂ, z * (z * (z * (z * b))) = z^4 * b from fun _ => by ring, hz.four, one_mul]

theorem erase_other (h : Aligned R) (e : lQuarter V = z • V) (a : weight l ≠ z) :
    coeffL l (R.ren i N V γ) = 0 := by
  have b := coeff_quarter l (R.ren i N V γ)
  rw [h, e, map_smul, Finsupp.smul_apply, map_smul, smul_eq_mul] at b
  exact (mul_eq_zero.mp (show (weight l - z) * coeffL l (R.ren i N V γ) = 0 by
    rw [sub_mul, b, sub_self])).resolve_left (sub_ne_zero.mpr a)

theorem filter_coeff (hz : Root z) (e : lQuarter V = z • V) :
    coeff l ((projectMap R).ren i N V γ) =
      if weight l = z then coeff l (R.ren i N V γ) else 0 := by
  change coeffL l _ = if _ then coeffL l _ else _
  split
  · next a =>
      simp only [projectMap, midpoint_ren, map_smul, map_add, smul_eq_mul,
        keep_conjugate _ i N γ l hz e a]
      ring
  · next a => exact erase_other _ i N γ l (aligned_project R) e a

theorem filter_norm (hz : Root z) (e : lQuarter V = z • V) :
    ‖coeff l ((projectMap R).ren i N V γ)‖ ≤ ‖coeff l (R.ren i N V γ)‖ := by
  rw [filter_coeff R i N γ l hz e]
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

end OrderedIndex

#print axioms OrderedIndex.keep_conjugate
#print axioms OrderedIndex.erase_other
#print axioms OrderedIndex.filter_coeff
#print axioms OrderedIndex.filter_norm
