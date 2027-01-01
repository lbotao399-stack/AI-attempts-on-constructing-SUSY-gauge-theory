import TargetLocalPairMass.Path

/-! The real part of the quadratic form is nonnegative, also at a singular endpoint. -/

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
theorem overlap_energy (g : Regular U) (v : Component N → ℂ) :
    0 ≤ (star v ⬝ᵥ (overlap cut U *ᵥ v)).re := by
  obtain ⟨A,a,_,e⟩ := overlap_form cut U g
  have iso : star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose,a,Matrix.vecMul_one]
  have f := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (v + A *ᵥ v))).1
  rw [star_add,add_dotProduct,dotProduct_add,dotProduct_add,iso,
      Matrix.star_dotProduct (A *ᵥ v) v] at f
  simp only [Complex.add_re,Complex.star_def,Complex.conj_re] at f
  rw [e,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,dotProduct_smul,
    dotProduct_add,Complex.smul_re,smul_eq_mul,Complex.add_re]
  linarith

theorem diagonal_energy (h : Slot N → ℝ) (hh : ∀ i, 0 ≤ h i) (v : Component N → ℂ) :
    0 ≤ (star v ⬝ᵥ (slotMass h *ᵥ v)).re := by
  rw [dotProduct, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Pi.star_apply,slotMass,Matrix.mulVec_diagonal,mul_left_comm,
    Complex.re_ofReal_mul,Complex.star_def,mul_comm _ (v i),Complex.mul_conj,
    Complex.ofReal_re]
  exact mul_nonneg (hh _) (Complex.normSq_nonneg _)

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.overlap_energy
#print axioms TargetLocalPairMass.diagonal_energy
