import TargetThinCollisions.Tuples

/-! The normalized spin-pair weights are real and nonnegative on injections, with exact permutation symmetry. -/

namespace TargetThinCollisions
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding factors word
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
theorem atom_symmetry (β : ℝ) (hc : IsCutoff c) {l r : List (Slot N)}
    (h : l.Nodup) (e : l.Perm r) (U : GaugeField (N*2)) :
    atom β c l U = atom β c r U := by
  by_cases hw : wilsonWeight β c U = 0
  · simp [TargetOccupationCoefficients.atom,nativeDensity,hw]
  have g := (wilsonFamily N β hc).regular U hw
  have a : TargetDistinctPairContacts.cofactor (actualD U) (word l 1) =
      TargetDistinctPairContacts.cofactor (actualD U) (word r 1) :=
    same (opposite N) (fermionLinks U) g h e
  rw [← amount β c U l,← amount β c U r,a]

def weight (β : ℝ) (hc : IsCutoff c) (v : Fin j → Slot N) : ℂ :=
  TargetCenteredSusceptibility.read N β c hc (word (List.ofFn v) 1)

theorem weight_nn (β : ℝ) (hc : IsCutoff c) {v : Fin j → Slot N}
    (hv : Function.Injective v) : 0 ≤ weight β hc v :=
  TargetDistinctPairContacts.physical β hc _ (List.nodup_ofFn.mpr hv) zero_le_one le_rfl

theorem total_weight (β : ℝ) (hc : IsCutoff c) (N : ℕ+) (j : ℕ) :
    ∑ v ∈ injective N j, weight β hc v =
      (j.factorial : ℂ) * (nativePoly N β c true).coeff j := by
  rw [all_orders β hc N j,← nsmul_eq_mul]
  refine sum_assignments N j (fun a =>
    TargetCenteredSusceptibility.read N β c hc (word a 1)) ?_
  intro l r h e
  rw [← atom_integral β hc l,← atom_integral β hc r]
  exact integral_congr_ae (Eventually.of_forall (atom_symmetry β hc h e))

end
end TargetThinCollisions

#print axioms TargetThinCollisions.atom_symmetry
#print axioms TargetThinCollisions.weight
#print axioms TargetThinCollisions.weight_nn
#print axioms TargetThinCollisions.total_weight
