import Paper.Grassmann
set_option autoImplicit false
noncomputable section
namespace Paper.LiteralSeam
open Matrix Complex Finset
open scoped BigOperators Matrix
variable {S : Type*} [Fintype S] [DecidableEq S]
abbrev Slot (S : Type*) := S × Fin 4 × Fin 3
def seamMatrix (z : S → ℂ) : Matrix (Slot S) (Slot S) ℂ := Matrix.diagonal (fun i=>z i.1)

lemma seam_transpose (z : S → ℂ) : (seamMatrix z)ᵀ=seamMatrix z := by
  unfold seamMatrix; rw [Matrix.diagonal_transpose]

lemma seam_det (z : S → ℂ) (h : ∀ x,z x*z x=1) : (seamMatrix z).det=1 := by
  rw [seamMatrix,Matrix.det_diagonal,Fintype.prod_prod_type]
  apply Finset.prod_eq_one
  intro x _
  change (∏ _ : Fin 4 × Fin 3, z x) = 1
  rw [Finset.prod_const]
  have hp : z x ^ 12 = 1 := by
    rw [show (12:ℕ)=2*6 by decide,pow_mul,pow_two,h,one_pow]
  simpa using hp

lemma seam_gen (z : S → ℂ) (i : Slot S) :
    subst (seamMatrix z) (gen i)=z i.1 • gen i := by
  rw [subst_gen]
  unfold seamMatrix
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

lemma seam_word (z : S → ℂ) (w : List (Slot S)) :
    subst (seamMatrix z) ((w.map gen).prod) =
      (w.map (fun i=>z i.1)).prod • (w.map gen).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons,List.prod_cons,map_mul,seam_gen,ih]
    rw [smul_mul_smul_comm,List.map_cons,List.prod_cons]

/-- Literal Grassmann change of seam, valid with any matrix and any
observable, with the exact orientation determinant one. -/
theorem seam_full (z : S → ℂ) (h : ∀ x,z x*z x=1)
    (A : Matrix (Slot S) (Slot S) ℂ) (F : Grass (Slot S)) :
    berezinOn (gaussianOn (seamMatrix z * A * seamMatrix z) * subst (seamMatrix z) F) =
      berezinOn (gaussianOn A * F) := by
  have hg : subst (seamMatrix z) (gaussianOn A) =
      gaussianOn (seamMatrix z * A * seamMatrix z) := by
    rw [gaussian_subst,seam_transpose]
  rw [←hg,←map_mul,berezin_subst,seam_det z h,one_mul]

theorem seam_ordered (z : S → ℂ) (h : ∀ x,z x*z x=1)
    (A : Matrix (Slot S) (Slot S) ℂ) (w : List (Slot S)) :
    (w.map (fun i=>z i.1)).prod *
      berezinOn (gaussianOn (seamMatrix z * A * seamMatrix z) * (w.map gen).prod) =
      berezinOn (gaussianOn A * (w.map gen).prod) := by
  have e := seam_full z h A ((w.map gen).prod)
  rw [seam_word,Algebra.mul_smul_comm,map_smul,smul_eq_mul] at e
  exact e

#print axioms seam_det
#print axioms seam_full
#print axioms seam_ordered
end Paper.LiteralSeam
