import TargetWardResponse.Contract

/-! Finite gamma sums in the original integral. An absolute estimate on the correction holds before integrating with its sign. -/

namespace TargetWardResponse
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow
open TargetForceContacts
variable (x : Paper.Lattice N) (α : Fin 4)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)

variable (f : Fin 4 → Fin 3 → Fin 4 → GaugeField (N*2) → ℂ)
    (h : ∀ μ a s, Integrable (f μ a s) (gaugeMeasure (N*2)))
local notation "ν" => gaugeMeasure (N*2)

include h

theorem contract_integrable :
    Integrable (fun U => contract α (fun μ a s => f μ a s U)) ν :=
  integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun s _ => (h μ a s).const_mul _

theorem contract_integral :
    (∫ U, contract α (fun μ a s => f μ a s U) ∂ν) =
      contract α (fun μ a s => ∫ U, f μ a s U ∂ν) := by
  simp only [contract, smul_eq_mul]
  rw [integral_finsetSum _ fun μ _ => integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun s _ => (h μ a s).const_mul _]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun s _ =>
    (h μ a s).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun s _ => (h μ a s).const_mul _]
  simp only [integral_const_mul]

theorem contract_absolute {B : ℝ} (b : ∀ μ a s, (∫ U, ‖f μ a s U‖ ∂ν) ≤ B) :
    (∫ U, ‖contract α (fun μ a s => f μ a s U)‖ ∂ν) ≤ 12 * B := by
  let g := fun μ a s U => ‖gamma μ α s‖ * ‖f μ a s U‖
  have i := fun μ a s => (show Integrable (g μ a s) ν from (h μ a s).norm.const_mul _)
  have q := fun μ a => integrable_finsetSum Finset.univ (fun s _ => i μ a s)
  have p := fun μ => integrable_finsetSum Finset.univ (fun a _ => q μ a)
  refine (integral_mono (contract_integrable α f h).norm
    (integrable_finsetSum Finset.univ (fun μ _ => p μ)) (fun U => ?_)).trans ?_
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)))
    exact (norm_smul _ _).le
  have e : (∑ μ : Fin 4, ∑ _a : Fin 3, ∑ s, ‖gamma μ α s‖ * B) = 12 * B := by
    simp only [← Finset.sum_mul, gamma_row]
    norm_num
  rw [integral_finsetSum _ (fun μ _ => p μ)]
  refine le_trans (Finset.sum_le_sum fun μ _ => ?_) e.le
  rw [integral_finsetSum _ (fun a _ => q μ a)]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [integral_finsetSum _ (fun s _ => i μ a s)]
  refine Finset.sum_le_sum fun s _ => ?_
  unfold g
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (b μ a s) (norm_nonneg _)

end
end TargetWardResponse

#print axioms TargetWardResponse.contract_integrable
#print axioms TargetWardResponse.contract_integral
#print axioms TargetWardResponse.contract_absolute
