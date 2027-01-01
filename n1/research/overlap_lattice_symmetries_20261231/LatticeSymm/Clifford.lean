import LatticeSymm.Components

/-! Clifford intertwining and the undotted spin block in the native basis. -/

noncomputable section

open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry
open LatticeDag.OneMap Recon.Quarter

open GoT GoT.Theory LatticeDag.FieldNodes
open scoped Matrix

namespace LatticeSymm

variable {ρ σ : Fin 4} {κ : SL2 × SL2}

/-- The gamma matrix multiplying the old spinor moves through the
quarter-turn matrix with the sign of the original direction. -/
theorem gamma_turn (h : ρ ≠ σ) (ν : Fin 4) :
    gammaSpin ν * spinT ρ σ =
    (dirSign σ ν : ℂ) • (spinT ρ σ * gammaSpin (Equiv.swap ρ σ ν)) := by
  have k : ∀ ρ σ : Fin 4, ρ ≠ σ → ∀ ν i j,
      (∑ b, gTable ν i b * ((if b = j then 1 else 0) - ∑ l, gTable σ b l * gTable ρ l j)) =
      (if ν = σ then -1 else 1) *
        ∑ b, ((if i = b then 1 else 0) - ∑ l, gTable σ i l * gTable ρ l b) *
          gTable (Equiv.swap ρ σ ν) b j := by decide +kernel
  ext i j
  have e := congrArg GaussianInt.toComplex (k ρ σ h ν i j)
  simp only [map_sum, map_mul] at e
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, spin_entry, gamma_table,
    mul_left_comm _ (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) _, mul_assoc, ← Finset.mul_sum]
  rw [e]
  unfold dirSign
  split_ifs <;> simp

/-- First chiral block in the ordered Weyl basis. -/
def upper (i : Fin 2) : Fin 4 := i.castLE (by decide)

def proj : Matrix (Fin 2) (Fin 4) ℂ := Matrix.of fun i j => if upper i = j then 1 else 0

theorem lift_entry (l : IsLift ρ σ κ) (i j : Fin 2) :
    κ.1.1 i j = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * GaussianInt.toComplex
      ((if i = j then 1 else 0) + ∑ b, tTable (σ + 1) i b * star (tTable (ρ + 1) j b)) := by
  rw [l.1]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
    tm_table, tmH_table, map_add, map_sum, map_mul, apply_ite GaussianInt.toComplex, map_one, map_zero]

theorem lift_times_upper (h : ρ ≠ σ) (l : IsLift ρ σ κ) :
    κ.1.1 * (proj * spinT ρ σ) = proj := by
  have k : ∀ ρ σ : Fin 4, ρ ≠ σ → ∀ i : Fin 2, ∀ j : Fin 4,
      (∑ b, ((if i = b then 1 else 0) + ∑ c, tTable (σ + 1) i c * star (tTable (ρ + 1) b c)) *
        ((if upper b = j then 1 else 0) - ∑ a, gTable σ (upper b) a * gTable ρ a j)) =
      if upper i = j then 2 else 0 := by decide
  ext i j
  have eq := congrArg GaussianInt.toComplex (k ρ σ h i j)
  simp only [map_sum, map_mul] at eq
  have pr (i j) : (proj * spinT ρ σ) i j = spinT ρ σ (upper i) j := by
    simp [Matrix.mul_apply, proj]
  rw [Matrix.mul_apply]
  simp only [pr, lift_entry l, spin_entry, mul_mul_mul_comm (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) _
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹), sq2, ← Finset.mul_sum, eq]
  simp only [proj, Matrix.of_apply]
  split_ifs <;> simp [map_ofNat]

theorem upper_spin (h : ρ ≠ σ) (l : IsLift ρ σ κ) :
    proj * spinT ρ σ = (κ.1⁻¹).1 * proj := by
  have e := congrArg ((κ.1⁻¹).1 * ·) (lift_times_upper h l)
  dsimp only at e
  rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_mul] at e
  exact e

end LatticeSymm

#print axioms LatticeSymm.gamma_turn
#print axioms LatticeSymm.lift_entry
#print axioms LatticeSymm.lift_times_upper
#print axioms LatticeSymm.upper_spin
