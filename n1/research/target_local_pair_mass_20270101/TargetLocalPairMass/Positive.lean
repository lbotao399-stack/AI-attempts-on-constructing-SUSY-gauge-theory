import TargetLocalPairMass.Interior
import TargetLocalPairMass.Orientation

/-! A real oriented Pfaffian along an accretive path cannot cross zero before the endpoint. -/

namespace TargetLocalPairMass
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
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
variable (cut : Paper.Lattice N) (U : GaugeField N)
theorem endpoint_nonneg {f : ℝ → ℝ} (c : Continuous f) (one : f 0 = 1)
    (ne : ∀ s, 0 ≤ s → s < 1 → f s ≠ 0) : 0 ≤ f 1 := by
  by_contra! z
  obtain ⟨s,hs,es⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1)
    c.continuousOn (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨z.le,by rw [one]; exact zero_le_one⟩)
  refine ne s hs.1 (lt_of_le_of_ne hs.2 ?_) es
  rintro rfl
  exact z.ne es

theorem positive (g : Regular U) (h : Slot N → ℝ) (hh : ∀ i, 0 ≤ h i) :
    0 ≤ oriented (overlap cut U + slotMass h) := by
  let f : ℝ → ℂ := fun s => oriented (pencil cut U h s)
  have c : Continuous f := oriented_continuous.comp (pencil_continuous cut U h)
  have im : ∀ s, (f s).im = 0 := fun s =>
    Complex.conj_eq_iff_im.mp (oriented_real (pencil_conjugation cut U g h s))
  have one : (f 0).re = 1 := by rw [show f 0 = 1 by simp [f,start,orientation_one],Complex.one_re]
  have ne : ∀ s, 0 ≤ s → s < 1 → (f s).re ≠ 0 := by
    intro s u v e
    have w : f s = 0 := Complex.ext e (im s)
    apply interior cut U g h hh u v
    rw [← oriented_square (pencil_charge cut U g h s)]
    change f s ^ 2 = 0
    rw [w]; norm_num
  rw [← finish cut U h]
  exact Complex.nonneg_iff.mpr ⟨endpoint_nonneg (Complex.continuous_re.comp c) one ne,
    (im 1).symm⟩

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.endpoint_nonneg
#print axioms TargetLocalPairMass.positive
