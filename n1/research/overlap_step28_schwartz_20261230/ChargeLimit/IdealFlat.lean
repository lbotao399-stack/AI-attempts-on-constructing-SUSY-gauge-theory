import ChargeLimit.IdealBasis

/-! The physical flat operators meet the two selection conditions. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

open Dispersion (plane)
variable {u : Component N → ℂ} {A : FieldOp N} {p q : Component N}

variable {B C X Y : FieldOp N}

lemma spin_free (cut : Lattice N) (S : Dispersion.Spin) :
    Free cut (onSpin S) := spin_basis cut fun _ => ⟨S,rfl⟩

lemma wilson_free (cut : Lattice N) :
    Free cut (hermitianWilson cut (trivialField N)) := by
  apply spin_basis cut
  intro q
  refine ⟨gammaFive * Dispersion.block (frequency q.1),?_⟩
  by_cases hv : (fourier cut).col q = 0
  · simp [hv]
  exact (column cut q).hermitian hv

lemma flat_free (cut : Lattice N) : Free cut (flat cut) := by
  apply spin_basis cut
  intro q
  refine ⟨(1/2:ℝ) • symbol (frequency q.1),?_⟩
  rw [Dispersion.spin_scale,Matrix.smul_mulVec,← (column cut q).action,smul_smul,
    one_div,inv_mul_cancel₀ (two_ne_zero (α:=ℝ)),one_smul]

lemma green_clean (cut : Lattice N) : Clean (green cut) := by
  have he : Clean (green cut * star (green cut)) := by
    apply clean_basis cut
    intro q
    refine ⟨(↑(eigen q.1)⁻¹ : ℂ) • (1:FieldOp N),Clean.one.scale _,?_⟩
    rw [green_action (column cut q),Matrix.smul_mulVec,Matrix.one_mulVec,
      Complex.coe_smul]
  have ht := he.mul (flat_free cut).color.star
  rwa [Matrix.mul_assoc,← star_mul,right,star_one,Matrix.mul_one] at ht

end ChargeLimit.Propagator
