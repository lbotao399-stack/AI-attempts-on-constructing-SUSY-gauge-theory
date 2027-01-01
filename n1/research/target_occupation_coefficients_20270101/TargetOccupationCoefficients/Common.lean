import TargetOccupationCoefficients.Quartic
import TargetOccupationCoefficients.Vacancy

/-! A preselected admissible collar for all multiples, and the fixed-field normalization before gauge integration. -/

namespace TargetOccupationCoefficients
open YM.CF Filter
open Paper hiding factors word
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
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
open TargetLocalPairMass
open TargetDistinctPairContacts
open Polynomial
theorem vacancy_zero (cut : Paper.Lattice N) (U : GaugeField N) (g : Regular U)
    (l : List (Slot N)) (hl : l.Nodup) :
    (switched (overlap cut U) l 0).det = 0 ↔
      ∀ a ∈ orderedSets l, TargetDistinctPairContacts.cofactor (overlap cut U) (word a 1) = 0 := by
  rw [← vacancy cut U g l hl,pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0),packet]
  exact Finset.sum_eq_zero_iff_of_nonneg fun a ha =>
    distinct cut U g a (sub_nodup hl ha) zero_le_one le_rfl

theorem no_odd :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ R > (0:ℝ), ∀ r ∈ Set.Ioc (0:ℝ) R,
      IsCutoff (collar r) ∧ ∀ (M : ℕ+) (β : ℝ) (U : GaugeField (M*2*B*2))
        (a : List (Slot (M*2*B))), a.Nodup → Odd a.length →
          atom β (collar r) a U = 0 := by
  obtain ⟨b,e⟩ := TargetCenteredSusceptibility.radii
  refine ⟨b,fun B u => ?_⟩
  obtain ⟨R,p,h⟩ := e B u
  exact ⟨R,p,fun r hr => ⟨(h r hr).1, fun M β U a ha ho =>
    odd_atom β ((h r hr).2 M) U a ha ho⟩⟩

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.vacancy_zero
#print axioms TargetOccupationCoefficients.no_odd
