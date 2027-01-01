import Su2Construction.Gradient

/-! Coordinate form of coercivity on the original antiperiodic shifts. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1PolarityConvergenceU01 ActualU1PolaritySpectralU01

open scoped ComplexOrder
open ActualU1WilsonGapAlgebraU01 ActualU1WilsonFrameU01

variable {n : ℕ}

theorem norm_read (A : Op n) (v : Slot n → ℂ) :
    (star v ⬝ᵥ (star A * A) *ᵥ v).re = ∑ i, ‖(A *ᵥ v) i‖^2 := by
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]
  change (star v ᵥ* Aᴴ ⬝ᵥ A *ᵥ v).re = _
  rw [← Matrix.star_mulVec,dotProduct,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (conj ((A *ᵥ v) i) * (A *ᵥ v) i).re = _
  rw [Complex.conj_mul']
  norm_cast

variable [NeZero n]

theorem free_energy (v : Slot n → ℂ) :
    (∑ μ : Fin 4, ∑ i, ‖v i - (shift 1 μ *ᵥ v) i‖^2) ≤
      28 * ∑ i, ‖(overlap 1 *ᵥ v) i‖^2 := by
  have h := (Complex.nonneg_iff.mp (no_extra_soft_modes.2 v)).1
  rw [Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re,sub_nonneg,Matrix.smul_mulVec_assoc,
    dotProduct_smul,smul_eq_mul] at h
  have hnum (x : ℂ) : ((28:ℂ) * x).re = 28 * x.re := by
    rw [Complex.mul_re]
    norm_num
  simp only [Fin.sum_univ_four,Matrix.add_mulVec,dotProduct_add,Complex.add_re,hnum,norm_read] at h
  simpa only [Fin.sum_univ_four,Matrix.sub_mulVec,Matrix.one_mulVec,Pi.sub_apply] using h

theorem single_axis_energy (v : Slot n → ℂ) (μ : Fin 4) :
    (∑ i, ‖v i - (shift 1 μ *ᵥ v) i‖^2) ≤
      28 * ∑ i, ‖(overlap 1 *ᵥ v) i‖^2 := by
  refine le_trans ?_ (free_energy v)
  exact Finset.single_le_sum
    (f := fun ν : Fin 4 => ∑ i, ‖v i - (shift 1 ν *ᵥ v) i‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ μ)

end XuGap.Su2Construction
end
