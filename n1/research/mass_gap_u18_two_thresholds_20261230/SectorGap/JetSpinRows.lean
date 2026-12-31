import Recon.Stmt.QuarterMap
import XuGap.ActualU1WilsonFrameU01

/-!
# The two spin matrices in the lattice symmetry test

Distinct axes are essential for a quarter turn. For the antilinear
reflection we additionally use symmetry of the matrix in the given
basis.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry Recon.Quarter
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
namespace SectorGap.LocalOrder.Jets

def Orthonormal (M : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ i j, ∑ k, star (M i k) * M j k = if i = j then 1 else 0

theorem reflected_rows (μ : Fin 4) : Orthonormal (chargeSpin * gammaSpin μ) := by
  have a : ∀ ν i j, spinTable ν i j = spinTable ν j i := by decide
  have s (i j : Fin 4) : (chargeSpin * gammaSpin μ) i j = (chargeSpin * gammaSpin μ) j i := by
    rw [spin_table,spin_table,a μ i j]
  intro i j
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (spin_inv μ i j)
  rw [s j k]

theorem spin_adj {ρ σ : Fin 4} (h : ρ ≠ σ) : spinT ρ σ * star (spinT ρ σ) = 1 := by
  have s : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [spinT,star_smul,star_sub,star_one,star_mul,gamma_star,gamma_star,gamma_cliff ρ σ h]
  have r : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp
  rw [r,smul_mul_smul_comm,s,sub_neg_eq_add,sub_mul,one_mul,mul_add,mul_one,gg_sq h]
  module

theorem quarter_rows {ρ σ : Fin 4} (h : ρ ≠ σ) : Orthonormal (spinT ρ σ) := by
  intro i j
  have b := congrFun (congrFun (spin_adj h) j) i
  simpa only [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply,mul_comm,eq_comm] using b

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.reflected_rows
#print axioms SectorGap.LocalOrder.Jets.spin_adj
#print axioms SectorGap.LocalOrder.Jets.quarter_rows
