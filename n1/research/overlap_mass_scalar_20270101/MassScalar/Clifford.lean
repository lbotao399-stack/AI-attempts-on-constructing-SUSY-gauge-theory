import Recon.Stmt.QuarterMap

/-! Transposition of two gamma matrices against the physical positive mass form. -/

noncomputable section

open Filter Topology Set Function
open Matrix LatticeGap Recon.Quarter XuGap.ActualFiniteSU2OverlapU01
namespace MassScalar

abbrev Four := Matrix (Fin 4) (Fin 4) ℂ

def form : Four := chargeSpin * ((1 / 2 : ℂ) • (1 + gradingSpin))

def skew : Fin 4 → Fin 4 → GaussianInt :=
  ![![0,-1,0,0], ![1,0,0,0], ![0,0,0,0], ![0,0,0,0]]

theorem form_table (i j) : form i j = GaussianInt.toComplex (skew i j) := by
  have one : (1 : Four) = !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [form, one]
  fin_cases i <;> fin_cases j <;>
    norm_num [chargeSpin, spinJ, gradingSpin, skew, GaussianInt.toComplex_def,
      Matrix.mul_apply, Fin.sum_univ_succ]

theorem skew_plane {ρ σ : Fin 4} (h : ρ ≠ σ) :
    (gammaSpin σ * gammaSpin ρ)ᵀ * form = -(form * (gammaSpin σ * gammaSpin ρ)) := by
  have test : ∀ ρ σ, ρ ≠ σ → ∀ i j,
      (∑ k, (∑ l, gTable σ k l * gTable ρ l i) * skew k j) =
        -(∑ k, skew i k * (∑ l, gTable σ k l * gTable ρ l j)) := by decide
  ext i j
  have e := congrArg GaussianInt.toComplex (test ρ σ h i j)
  simp only [map_sum, map_mul, map_neg] at e
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, gamma_table, form_table]
  exact e

end MassScalar

#print axioms MassScalar.form_table
#print axioms MassScalar.skew_plane
