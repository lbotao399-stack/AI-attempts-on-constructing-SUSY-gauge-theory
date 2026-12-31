import Recon.Stmt.QuarterMap

/-! The time reflection is antilinear. The right hand side of the spin
intertwining identity therefore conjugates the quarter turn. -/

noncomputable section

open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry
open LatticeDag.OneMap Recon.Quarter

namespace LatticeSymm

theorem spin_entry (ρ σ i j : Fin 4) :
    spinT ρ σ i j = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      GaussianInt.toComplex ((if i = j then 1 else 0) - ∑ k, gTable σ i k * gTable ρ k j) := by
  simp only [spinT, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply,
    Matrix.mul_apply, gamma_table, map_sum, map_mul, map_sub, apply_ite GaussianInt.toComplex,
    map_one, map_zero]

theorem spin_intertwine {ρ σ : Fin 4} (h : ρ ≠ σ) (i j : Fin 4) :
    (∑ k, (chargeSpin * gammaSpin ρ) i k * spinT ρ σ k j) =
    ∑ k, star (spinT ρ σ i k) * (chargeSpin * gammaSpin σ) k j := by
  have eq : ∀ a b, a ≠ b → ∀ i j,
      (∑ k, spinTable a i k * ((if k = j then 1 else 0) - ∑ l, gTable b k l * gTable a l j)) =
       ∑ k, star ((if i = k then 1 else 0) - ∑ l, gTable b i l * gTable a l k) * spinTable b k j := by
    decide
  have v := congrArg GaussianInt.toComplex (eq ρ σ h i j)
  simp only [map_sum, map_mul, GaussianInt.toComplex_star] at v
  simp only [spin_table, spin_entry, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
  simp only [mul_left_comm _ (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) _, mul_assoc,
    ← Finset.mul_sum]
  exact congrArg ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ·) v

end LatticeSymm

#print axioms LatticeSymm.spin_entry
#print axioms LatticeSymm.spin_intertwine
