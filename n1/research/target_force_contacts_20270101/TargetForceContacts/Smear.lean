import TargetForceContacts.Local

/-! Arbitrary finite smearings of the two strength factors, still inside one lattice integral. -/

namespace TargetForceContacts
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
variable {ι : Type*} [Fintype ι] (i : ι → Component N) (y : ι → Paper.Lattice N)
variable (ρ σ t θ η : ι → Fin 4) (w : ι → ℂ)

def smeared (U : GaugeField (N*2)) : Grassmann N :=
  ∑ j, w j • withStrength (i j) (y j) (ρ j) (σ j) (t j) (θ j) (η j) U

theorem smeared_bound (β : ℝ) (hc : IsCutoff c) (m : ℕ)
    (d : ∀ j, w j ≠ 0 → 1 + m * 2 < separation (y j) (i j).1) :
    ‖expectation β c (smeared i y ρ σ t θ η w)‖ ≤
      (∑ j, ‖w j‖) * (256 * rho^m * √3) := by
  let f := fun j => withStrength (i j) (y j) (ρ j) (σ j) (t j) (θ j) (η j)
  have e : law β c (smeared i y ρ σ t θ η w) =
      fun U => ∑ j, w j * law β c (f j) U := by
    funext U
    unfold smeared
    rw [law_sum]
    exact Finset.sum_congr rfl fun j _ => law_smul _ _ (f j) (fun _ => w j) U
  have h : ∀ j ∈ Finset.univ, Integrable (fun U => w j * law β c (f j) U)
      (gaugeMeasure (N*2)) := by
    intro j _
    by_cases nz : w j = 0
    · simp [nz]
    exact (two_strengths _ _ _ _ _ _ _ β hc m (d j nz)).1.const_mul _
  rw [← reading_law, e, integral_finsetSum _ h, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [integral_const_mul, norm_mul, reading_law]
  by_cases nz : w j = 0
  · simp [nz]
  exact mul_le_mul_of_nonneg_left
    (two_strengths _ _ _ _ _ _ _ β hc m (d j nz)).2 (norm_nonneg _)

end
end TargetForceContacts

#print axioms TargetForceContacts.smeared
#print axioms TargetForceContacts.smeared_bound
