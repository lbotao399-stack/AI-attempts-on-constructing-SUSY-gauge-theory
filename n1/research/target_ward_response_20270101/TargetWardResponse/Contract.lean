import TargetWardResponse.ShiftBound

/-! A fixed gamma row in the spin indices of the original forward response, summed before taking gauge expectation. -/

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

def contract {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (g : Fin 4 → Fin 3 → Fin 4 → M) : M :=
  ∑ μ, ∑ a, ∑ s, gamma μ α s • g μ a s

theorem contract_law (β : ℝ) (c : SU2 → ℝ)
    (F : Fin 4 → Fin 3 → Fin 4 → GaugeField (N*2) → Grassmann N) (U : GaugeField (N*2)) :
    law β c (fun V => contract α (fun μ a s => F μ a s V)) U =
      contract α (fun μ a s => law β c (F μ a s) U) := by
  unfold contract
  rw [law_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [law_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [law_sum]
  exact Finset.sum_congr rfl fun s _ => law_smul _ _ (F μ a s) (fun _ => gamma μ α s) U

theorem contract_sub {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f g : Fin 4 → Fin 3 → Fin 4 → M) :
    contract α (fun μ a s => f μ a s - g μ a s) = contract α f - contract α g := by
  simp only [contract, smul_sub, Finset.sum_sub_distrib]

theorem contract_congr {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : Fin 4 → Fin 3 → Fin 4 → M} (h : ∀ μ a s, f μ a s = g μ a s) :
    contract α f = contract α g := congrArg (contract α) (funext fun μ =>
      funext fun a => funext (h μ a))

theorem contract_bound (f : Fin 4 → Fin 3 → Fin 4 → ℂ) {B : ℝ}
    (h : ∀ μ a s, ‖f μ a s‖ ≤ B) : ‖contract α f‖ ≤ 12 * B := by
  have e : (∑ μ : Fin 4, ∑ _a : Fin 3, ∑ s, ‖gamma μ α s‖ * B) = 12 * B := by
    simp only [← Finset.sum_mul, gamma_row]
    norm_num
  refine le_trans ?_ e.le
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h μ a s) (norm_nonneg _)

end
end TargetWardResponse

#print axioms TargetWardResponse.contract
#print axioms TargetWardResponse.contract_law
#print axioms TargetWardResponse.contract_sub
#print axioms TargetWardResponse.contract_congr
#print axioms TargetWardResponse.contract_bound
