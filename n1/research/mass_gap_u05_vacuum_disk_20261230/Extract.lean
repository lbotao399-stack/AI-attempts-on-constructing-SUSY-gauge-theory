import SeaDisk.Mirror

/-! Extract a normalized real-axis factor at an axis root, counting the zero root just once. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r b : ℝ}
open scoped ComplexOrder

theorem split_opposite (h : Mirrored P) (e : P.eval z = 0) (n : z ≠ 0) :
    X ^ 2 + C (-(z^2)) ∣ P := by
  obtain ⟨Q,rfl⟩ := dvd_iff_isRoot.mpr e
  have w := h.opposite e
  rw [eval_mul,eval_sub,eval_X,eval_C] at w
  have r : Q.eval (-z) = 0 := (mul_eq_zero.mp w).resolve_left (by
    intro t
    exact n (by linear_combination -t / 2))
  obtain ⟨R,rfl⟩ := dvd_iff_isRoot.mpr r
  refine ⟨R,?_⟩
  rw [map_neg,map_neg,map_pow]
  ring

theorem extract_axis (h : Mirrored P) (a : Axial P) (d : 0 < P.natDegree) :
    ∃ R : ℂ[X], ∃ x : ℝ, 0 < x ∧ R.eval 1 = (x:ℂ) ∧
      0 < R.natDegree ∧ Bright R ∧ Mirrored R ∧ R ∣ P := by
  obtain ⟨z,w⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.mp d).ne'
  by_cases n : z = 0
  · subst z
    refine ⟨X,1,zero_lt_one,by simp,by simp,bright_X,mirror_X,?_⟩
    simpa using dvd_iff_isRoot.mpr w
  have b := a z w
  refine ⟨X^2+C (-(z^2)),1+‖-(z^2)‖,by positivity,?_,?_,
    (bright_X.pow 2).add (bright_C b),mirror_quad _,split_opposite h w n⟩
  · rw [eval_add,eval_pow,eval_X,eval_C,one_pow,Complex.ofReal_add,
      Complex.ofReal_one,← axis_norm b]
  · rw [natDegree_X_pow_add_C]
    decide

#print axioms SeaDisk.split_opposite
#print axioms SeaDisk.extract_axis

end SeaDisk
end
