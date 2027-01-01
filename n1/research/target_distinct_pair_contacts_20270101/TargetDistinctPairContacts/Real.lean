import TargetDistinctPairContacts.Product

/-! Reality follows from the signed finite expansion before any division by the massless Pfaffian. -/

namespace TargetDistinctPairContacts
open YM.CF Filter
open Paper hiding factors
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
variable (cut : Paper.Lattice N) (U : GaugeField N)
theorem cofactor_raw (g : Regular U) (l : List (Slot N)) :
    0 ≤ cofactor (overlap cut U) (word l 0) := by
  rw [raw_word]
  exact unshifted cut U g l

theorem reality (g : Regular U) (l a : List (Slot N)) (t : ℝ) :
    (cofactor (overlap cut U) (factors a * word l t)).im = 0 := by
  induction l generalizing a with
  | nil =>
    rw [show word ([] : List (Slot N)) t = 1 by simp [word],mul_one]
    exact (Complex.nonneg_iff.mp (unshifted cut U g a)).2.symm
  | cons q l ih =>
    rw [recurrence,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,ih,ih]
    ring

theorem cofactor_real (g : Regular U) (l : List (Slot N)) (t : ℝ) :
    (cofactor (overlap cut U) (word l t)).im = 0 := by
  simpa [factors] using reality cut U g l [] t

theorem cofactor_cont (D : FieldOp N) (l : List (Slot N)) :
    Continuous (fun t => cofactor D (word l t)) := by
  simpa [factors] using continuous_word D l []

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.cofactor_raw
#print axioms TargetDistinctPairContacts.reality
#print axioms TargetDistinctPairContacts.cofactor_real
#print axioms TargetDistinctPairContacts.cofactor_cont
