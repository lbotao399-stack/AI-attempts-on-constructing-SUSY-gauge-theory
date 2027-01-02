import MinorOverlap

/-! # Conjugating a singular diagonal source

Factor out the two charge matrices before applying entrywise conjugation.
The doubled intertwiner preserves singularity even if the overlap matrix
has a kernel.
-/
namespace Paper.Occupied
open Matrix

theorem source_conjugate {ι : Type} [Fintype ι] [DecidableEq ι]
    (C D J : Matrix ι ι ℂ) (hC : C.det ≠ 0) (hJ : J.det ≠ 0)
    (hD : J * D.map star = D * J)
    (r : ι → ℂ)
    (hR : J * diagonal (fun i => star (r i)) = diagonal (fun i => star (r i)) * J) :
    (fromBlocks (C * (diagonal r - 1)) C C (C * (D - 1))).det = 0 →
      (fromBlocks (C * (diagonal (fun i => star (r i)) - 1)) C C (C * (D - 1))).det = 0 := by
  let B := fun s : ι → ℂ => fromBlocks (diagonal s - 1) 1 1 (D - 1)
  let K := fromBlocks J 0 0 J
  have fac (s : ι → ℂ) :
      (fromBlocks (C * (diagonal s - 1)) C C (C * (D - 1))).det =
        C.det * C.det * (B s).det := by
    rw [← det_fromBlocks_zero₂₁ C (0 : Matrix ι ι ℂ) C, ← det_mul]
    unfold B
    rw [fromBlocks_multiply]
    simp only [zero_mul, mul_one, add_zero, zero_add]
  have hK : K.det ≠ 0 := by
    unfold K
    rw [det_fromBlocks_zero₂₁]
    exact mul_ne_zero hJ hJ
  have hs (A : Matrix ι ι ℂ) : (A - 1).map star = A.map star - 1 := by
    rw [Matrix.map_sub star star_sub, Matrix.map_one star (star_zero ℂ) (star_one ℂ)]
  have hi : K * (B r).map star = B (fun i => star (r i)) * K := by
    unfold K B
    rw [fromBlocks_map, fromBlocks_multiply, fromBlocks_multiply]
    simp only [hs, diagonal_map (star_zero ℂ), Matrix.map_one star (star_zero ℂ) (star_one ℂ),
      zero_mul, mul_zero, zero_add, add_zero, mul_sub, sub_mul, mul_one, one_mul, hR, hD, sub_self]
  intro h
  rw [fac] at h ⊢
  have hr : (B r).det = 0 := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hC hC)
  have hc : ((B r).map star).det = 0 := by
    rw [← conjTranspose_transpose, det_transpose, det_conjTranspose, hr, star_zero]
  have e := congrArg Matrix.det hi
  rw [det_mul, det_mul, hc, mul_zero] at e
  rw [(mul_eq_zero.mp e.symm).resolve_right hK, mul_zero]

end Paper.Occupied
