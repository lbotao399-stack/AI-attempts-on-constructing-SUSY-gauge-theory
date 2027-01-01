import TargetForceContacts.Parts

/-! Add the zero integrals on the original measure, without extracting field-dependent colors from the integral. -/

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

theorem zeroMean.add {F G : GaugeField (N*2) → ℂ} (f : zeroMean F) (g : zeroMean G) :
    zeroMean fun U => F U + G U :=
  ⟨f.1.add g.1, by rw [integral_add f.1 g.1, f.2, g.2, zero_add]⟩

theorem zeroMean.sum {ι : Type*} [Fintype ι]
    {H : ι → GaugeField (N*2) → ℂ} (h : ∀ j, zeroMean (H j)) :
    zeroMean fun U => ∑ j, H j U := by
  have p : ∀ j ∈ Finset.univ, Integrable (H j) (gaugeMeasure (N*2)) :=
    fun j _ => (h j).1
  refine ⟨integrable_finsetSum _ p, ?_⟩
  rw [integral_finsetSum _ p]
  exact Finset.sum_eq_zero fun j _ => (h j).2

theorem law_add (β : ℝ) (c : SU2 → ℝ)
    (F G : GaugeField (N*2) → Grassmann N) (U : GaugeField (N*2)) :
    law β c (fun V => F V + G V) U = law β c F U + law β c G U := by
  simp only [law, nativeDensity, mul_add, map_add, add_div]

theorem sites (x : Paper.Lattice N) (μ : Fin 4) (y : Paper.Lattice N) (m : ℕ)
    (d : 1 + m * 2 < separation y x) :
    x ≠ y ∧ x - unitStep μ ≠ y := by
  constructor
  · rintro rfl
    simp only [separation_self] at d
    omega
  · rintro rfl
    rw [separation_comm, separation, sub_sub_cancel] at d
    have h : pdist (unitStep μ : Paper.Lattice N) ≤ 1 := pdist_step _
    omega

end
end TargetForceContacts

#print axioms TargetForceContacts.zeroMean.add
#print axioms TargetForceContacts.zeroMean.sum
#print axioms TargetForceContacts.law_add
#print axioms TargetForceContacts.sites
