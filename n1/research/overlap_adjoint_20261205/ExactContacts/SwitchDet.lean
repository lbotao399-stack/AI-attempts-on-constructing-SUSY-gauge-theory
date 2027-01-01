import ExactContacts.MixedChange

/-!
# The principal minor identity on the invertible locus
-/

noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder ComplexConjugate
namespace ExactContacts.Marked

variable {I : Type} [Fintype I] [DecidableEq I] {D : Matrix I I ℂ}

variable {k : ℕ} {l : Fin k → I}

def rowSet (l : Fin k → I) := Finset.univ.image l

omit [Fintype I] in
theorem selected_rows (e : Function.Injective l) (V : Matrix I I ℂ) :
    (1 : Matrix I I ℂ).submatrix id l * V.submatrix l id =
      Matrix.of fun i j => if i ∈ rowSet l then V i j else 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.of_apply]
  by_cases h : i ∈ rowSet l
  · rw [if_pos h]
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    simp [Matrix.one_apply,e.eq_iff]
  rw [if_neg h]
  refine Finset.sum_eq_zero fun u _ => ?_
  have t : i ≠ l u := fun a => h (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,a.symm⟩)
  simp [Matrix.one_apply,t]

theorem switched_minor (e : Function.Injective l) {F : Matrix I I ℂ} (v : D * F = 1) :
    (switched D (rowSet l)).det = ((F - 1).submatrix l l).det * D.det := by
  let A := (1 : Matrix I I ℂ).submatrix id l
  let B := (F-1-1).submatrix l id
  have h : switched D (rowSet l) * F = 1 + A * B := by
    unfold A B
    rw [selected_rows e]
    ext i j
    rw [Matrix.add_apply,Matrix.of_apply,Matrix.mul_apply]
    by_cases a : i ∈ rowSet l
    · simp only [switch_row,if_pos a]
      rw [← Matrix.mul_apply,Matrix.sub_mul,one_mul,v,Matrix.sub_apply,Matrix.sub_apply,
        Matrix.sub_apply]
      ring
    simp only [switch_row,if_neg a,add_zero]
    rw [←Matrix.mul_apply,v]
  have g : 1 + B*A = (F-1).submatrix l l := by
    have m := Matrix.submatrix_mul (F-1-1) (1 : Matrix I I ℂ) l id l Function.bijective_id
    rw [Matrix.mul_one] at m
    rw [show B * A = _ from m.symm,Matrix.submatrix_sub]
    simp only [Pi.sub_apply,Matrix.submatrix_one l e,add_sub_cancel]
  have y : switched D (rowSet l) = (1 + A * B) * D := by
    rw [←h,Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp v,Matrix.mul_one]
  rw [y,Matrix.det_mul,Matrix.det_one_add_mul_comm,g]

end ExactContacts.Marked
