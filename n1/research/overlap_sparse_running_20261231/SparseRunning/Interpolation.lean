import SparseRunning.Triangle

/-! The six one-slot frequencies are powers of two. Their 21 unordered sums are distinct modulo 65. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

def freq (p : Fin 6 × Fin 6) : ℕ := 2 ^ p.1.val + 2 ^ p.2.val

theorem residues : (∀ i : Tri 6, freq i.val < 65) ∧
    ∀ i j : Tri 6, freq i.val = freq j.val → i = j := by
  decide

def index : Fin 21 ≃ Tri 6 := (Fintype.equivFinOfCardEq (show Fintype.card (Tri 6) = 21 from by decide)).symm

def unitPhase : ℂ := 2 * (Real.pi : ℂ) * Complex.I / (65 : ℕ)

def phase (i : Fin 21) := Complex.exp unitPhase ^ freq (index i).val

theorem phase_period (i : Fin 21) : phase i ^ 65 = 1 := by
  rw [phase, ← pow_mul, Nat.mul_comm, pow_mul]
  exact (congrArg (fun x : ℂ => x ^ freq (index i).val)
    (Complex.isPrimitiveRoot_exp 65 (by decide)).pow_eq_one).trans (one_pow _)

theorem phase_injective : Injective phase := by
  intro i j h
  apply index.injective
  apply residues.2
  exact (Complex.isPrimitiveRoot_exp 65 (by decide)).pow_inj (residues.1 _) (residues.1 _) h

theorem solve_vdm {n : ℕ} (ζ : Fin n → ℂ) (inj : Injective ζ) (b : Fin n → ℂ) :
    ∃ v : Fin n → ℂ, ∀ j : Fin n, ∑ i, v i * ζ i ^ j.val = b j := by
  let A := Matrix.vandermonde ζ
  have det : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr inj)
  refine ⟨Matrix.vecMul b A⁻¹,fun j => ?_⟩
  change Matrix.vecMul (Matrix.vecMul b A⁻¹) A j = b j
  rw [Matrix.vecMul_vecMul,A.nonsing_inv_mul det,Matrix.vecMul_one]

theorem interpolate (b : Fin 21 → ℂ) :
    ∃ v : Fin 21 → ℂ, ∀ j : Fin 21, ∑ i, v i * phase i ^ j.val = b j :=
  solve_vdm phase phase_injective b

end SparseRunning

#print axioms SparseRunning.residues
#print axioms SparseRunning.phase_period
#print axioms SparseRunning.phase_injective
#print axioms SparseRunning.solve_vdm
#print axioms SparseRunning.interpolate
