import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators

/-! The actual AP seam sign does not enter positive path weights:
it multiplies the real adjoint color transport with trivial spin.
The color × spin product is reindexable to spin × color. -/

noncomputable section
open scoped Matrix
namespace U07NativeTransport

abbrev C3 := Matrix (Fin 3) (Fin 3) ℂ
abbrev C12 := Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ

def color (O : Matrix (Fin 3) (Fin 3) ℝ) : C3 := O.map Complex.ofReal

def seamColor (s : ℝ) (O : Matrix (Fin 3) (Fin 3) ℝ) : C3 :=
  (s : ℂ) • color O

def signedSpinColor (s : ℝ) (O : Matrix (Fin 3) (Fin 3) ℝ) : C12 :=
  Matrix.blockDiagonal (fun _ : Fin 4 => seamColor s O)

theorem color_orthogonal_to_unitary (O : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : Oᵀ * O = 1) : (color O)ᴴ * color O = 1 := by
  have h (i j : Fin 3) : (color O)ᴴ i j = (O j i : ℂ) := by
    simp [color]
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [h]
  change (∑ k : Fin 3, (O k i : ℂ)*(O k j : ℂ)) = (1 : C3) i j
  have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => (M i j : ℂ)) hO
  rw [Matrix.mul_apply] at hh
  push_cast at hh
  by_cases hij : i=j <;> simpa [Matrix.one_apply,hij] using hh

theorem seam_color_unitary (O : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : Oᵀ*O=1) (s : ℝ) (hs : s*s=1) :
    (seamColor s O)ᴴ * seamColor s O = 1 := by
  have hs' : (s:ℂ)*(s:ℂ)=1 := by exact_mod_cast hs
  unfold seamColor
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    smul_mul_smul_comm, hs', one_smul, color_orthogonal_to_unitary O hO]

theorem signed_spin_color_unitary (O : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : Oᵀ*O=1) (s : ℝ) (hs : s*s=1) :
    (signedSpinColor s O)ᴴ * signedSpinColor s O = 1 := by
  unfold signedSpinColor
  rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
  simp_rw [seam_color_unitary O hO s hs]
  exact Matrix.blockDiagonal_one

theorem path_product_unitary (l : List C12)
    (hu : ∀ A ∈ l, Aᴴ * A = 1) : l.prodᴴ * l.prod = 1 := by
  induction l with
  | nil => simp
  | cons A l ih =>
    have hA := hu A (List.mem_cons_self)
    have hl := ih (fun B hB => hu B (List.mem_cons_of_mem A hB))
    rw [List.prod_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᴴ A l.prod, hA, one_mul, hl]

#print axioms U07NativeTransport.color_orthogonal_to_unitary
#print axioms U07NativeTransport.seam_color_unitary
#print axioms U07NativeTransport.signed_spin_color_unitary
#print axioms U07NativeTransport.path_product_unitary
end U07NativeTransport
