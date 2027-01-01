import TargetLocalPairMass.Accretive

/-! Strict real-part bound before reaching the endpoint. No positive lower bound on the masses is needed. -/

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
theorem interior (g : Regular U) (h : Slot N → ℝ) (hh : ∀ i, 0 ≤ h i)
    {s : ℝ} (hs : 0 ≤ s) (ht : s < 1) :
    det (pencil cut U h s) ≠ 0 := by
  intro z
  obtain ⟨v,h0,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  have p : 0 < (star v ⬝ᵥ v).re := by
    have a := dotProduct_star_self_nonneg v
    have b : star v ⬝ᵥ v ≠ 0 := fun e => h0 (dotProduct_star_self_eq_zero.mp e)
    exact (Complex.lt_def.mp (lt_of_le_of_ne a (Ne.symm b))).1
  have e := congrArg (fun w : Component N → ℂ => (star v ⬝ᵥ w).re) hv
  simp only [pencil,massive,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_add,dotProduct_smul,dotProduct_zero,Complex.zero_re,Complex.add_re,
    Complex.smul_re,smul_eq_mul] at e
  have u := mul_nonneg hs (overlap_energy cut U g v)
  have w := mul_nonneg hs (diagonal_energy h hh v)
  linarith [mul_pos (sub_pos.mpr ht) p]

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.interior
