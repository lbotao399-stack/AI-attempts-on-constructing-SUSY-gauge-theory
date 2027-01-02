import ExactContacts.SourceBlock
import ExactContacts.OperatorChange
import LinkVolume.FiniteSign

/-!
# Uniform operator bounds for the extra diagonal slots
-/

noncomputable section
namespace ExactContacts.Sampling

open scoped Matrix Matrix.L2OpNorm
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap ExactContacts.Marked
variable {n : ℕ} [NeZero n] {k d : ℕ} {β z r : ℝ} {A B : Op n} {U : Config n}

omit [NeZero n] in
theorem balanced_op (h : Balanced A) : ‖A‖ ≤ 1 := by
  rw [ExactContacts.Marked.Balanced,star_sub,star_one,mul_sub,mul_one,sub_mul,one_mul] at h
  have q : (2:ℂ) • (star A*A) = star A + A := by
    rw [two_smul]
    symm
    apply sub_eq_zero.mp
    exact (show star A + A - (star A*A + star A*A) = _ by abel).trans h
  have t := norm_add_le (star A) A
  rw [←q,norm_smul,Complex.norm_ofNat,CStarRing.norm_star_mul_self,norm_star] at t
  nlinarith

def projector (j : Slot n) := Matrix.diagonal (fun i => if i = j then (1:ℂ) else 0)

omit [NeZero n] in
theorem projector_bound (j : Slot n) : ‖projector j‖ ≤ 1 := by
  have h : star (projector j) = projector j := by
    ext p q
    simp only [projector,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
    by_cases v : p = q
    · subst q; simp
    simp [v,Ne.symm v]
  have e : projector j * projector j = projector j := by
    rw [projector,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext p
    split <;> simp
  have a := CStarRing.norm_star_mul_self (x:=projector j)
  rw [h,e] at a
  nlinarith

omit [NeZero n] in
theorem extra_sum (l : Fin k → Slot n) : extra l = ∑ i, projector (l i) := by
  ext p q
  simp only [extra,Matrix.mul_apply,Matrix.submatrix_apply,id_eq,Matrix.one_apply,
    Matrix.sum_apply,projector,Matrix.diagonal_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : p = l j
  · subst p
    simp
  simp [e]

omit [NeZero n] in
theorem extra_norm (l : Fin k → Slot n) : ‖extra l‖ ≤ k := by
  rw [extra_sum]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum fun j _ => projector_bound (l j)).trans_eq
  simp

end ExactContacts.Sampling
