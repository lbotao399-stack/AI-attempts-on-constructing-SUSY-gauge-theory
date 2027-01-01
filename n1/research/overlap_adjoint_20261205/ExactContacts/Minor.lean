import Mathlib

/-!
# A three by three positive principal minor

The two equal diagonal entries come from the two spin slots in
one colour at one site. The zero diagonal case needs no division.
-/

noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder
namespace ExactContacts.Marked

variable {I : Type} [Fintype I] {A : Matrix I I ℂ}

theorem det_nonneg [DecidableEq I] (h : A.PosSemidef) : 0 ≤ A.det := by
  obtain ⟨B,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp h
  rw [Matrix.det_mul,Matrix.det_conjTranspose,Complex.star_def,mul_comm,Complex.mul_conj,
    Complex.nonneg_iff]
  exact ⟨Complex.normSq_nonneg _,rfl⟩

theorem diag_nonneg (h : A.PosSemidef) (i : I) : 0 ≤ A i i := by
  simpa only [Matrix.det_fin_one,Matrix.submatrix_apply] using
    det_nonneg (h.submatrix (fun _ : Fin 1 => i))

theorem zero_column (h : A.PosSemidef) (i : I) (e : A i i = 0) (j : I) :
    A j i = 0 := by
  classical
  have t : star (Pi.single i (1 : ℂ) : I → ℂ) = Pi.single i 1 := by
    funext k
    simp [Pi.single_apply,apply_ite star]
  have z : A *ᵥ Pi.single i (1 : ℂ) = 0 := by
    apply (h.dotProduct_mulVec_zero_iff _).mp
    rw [t,single_dotProduct,Matrix.mulVec_single]
    simpa using e
  rw [Matrix.mulVec_single] at z
  simpa using congrFun z j

theorem two_columns (h : A.PosSemidef) (i j k : I)
    (a : A i i = A j j) (b : A i j = 0) :
    0 ≤ A i i * A k k - A k i * A i k - A k j * A j k := by
  have c : A j i = 0 := by rw [← h.1.apply j i,b,star_zero]
  by_cases z : A i i = 0
  · rw [zero_column h i z k,zero_column h j (a.symm.trans z) k,z]
    simp
  have t := det_nonneg (h.submatrix ![i,j,k])
  have d : (A.submatrix ![i,j,k] ![i,j,k]).det =
      A i i * (A i i * A k k - A k i * A i k - A k j * A j k) := by
    simp only [Matrix.det_fin_three,Matrix.submatrix_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,show (![i,j,k] : Fin 3 → I) 2 = k from rfl,b,c,← a]
    ring
  rw [d] at t
  obtain ⟨r,s⟩ := Complex.nonneg_iff.mp (diag_nonneg h i)
  have p : 0 < (A i i).re := r.lt_of_ne fun v => z (Complex.ext v.symm s.symm)
  rw [Complex.nonneg_iff,Complex.mul_re,Complex.mul_im,← s,zero_mul,sub_zero,zero_mul,add_zero] at t
  exact Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_right t.1 p,
    (mul_eq_zero.mp t.2.symm).resolve_left p.ne' |>.symm⟩

end ExactContacts.Marked
