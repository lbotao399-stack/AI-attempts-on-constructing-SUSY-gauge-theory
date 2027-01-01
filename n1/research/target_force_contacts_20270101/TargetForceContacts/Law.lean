import TargetForceContacts.Flat

/-! Normalized densities remain linear even where the bare weight vanishes. Only the vacuum scalar divides the integral. -/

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

def law (β : ℝ) (c : SU2 → ℝ) (F : GaugeField (N*2) → Grassmann N)
    (U : GaugeField (N*2)) : ℂ := nativeDensity β c (F U) U / vacuumZ N β c

variable (β : ℝ) (c : SU2 → ℝ)
    (F G : GaugeField (N*2) → Grassmann N) (d : GaugeField (N*2) → ℂ)

theorem reading_law :
    (∫ U, law β c F U ∂gaugeMeasure (N*2)) = expectation β c F := by
  unfold law
  rw [integral_div]
  rfl

theorem law_sub (U : GaugeField (N*2)) :
    law β c (fun V => F V - G V) U = law β c F U - law β c G U := by
  simp only [law, nativeDensity, mul_sub, map_sub, sub_div]

theorem law_smul (U : GaugeField (N*2)) :
    law β c (fun V => d V • F V) U = d U * law β c F U := by
  simp only [law, nativeDensity, mul_smul_comm, map_smul, smul_eq_mul]
  ring

theorem law_sum {ι : Type*} [Fintype ι] (H : ι → GaugeField (N*2) → Grassmann N)
    (U : GaugeField (N*2)) :
    law β c (fun V => ∑ j, H j V) U = ∑ j, law β c (H j) U := by
  simp only [law, nativeDensity, Finset.mul_sum, map_sum, Finset.sum_div]

end
end TargetForceContacts

#print axioms TargetForceContacts.law
#print axioms TargetForceContacts.reading_law
#print axioms TargetForceContacts.law_sub
#print axioms TargetForceContacts.law_smul
#print axioms TargetForceContacts.law_sum
