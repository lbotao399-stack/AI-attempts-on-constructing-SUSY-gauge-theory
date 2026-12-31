import BoundaryWords.TwoLetters

/-! A single unscaled charge contraction reads precisely one diagonal entry of the inverse massive operator times the same vacuum. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder
open MeasureTheory LatticeGap TwistedVacuum PairedWords
open XuGap.ActualU1SourceWellDefinedU01
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped BigOperators
variable {i j : Slot n}

theorem inverse_mass (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    massive U m * (massive U m)⁻¹ = 1 := by
  rw [Matrix.inv_eq_right_inv (frame_right h p b),frame_right h p b]

theorem pull_charge (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) (i : Slot n) :
    orderedMatrix ((massive U m)⁻¹)ᵀ (slotOrder n i) ᵥ*
      orderedMatrix (majoranaMatrix U m) = orderedMatrix charge (slotOrder n i) := by
  have t : ((massive U m)⁻¹)ᵀ * majoranaMatrix U m = charge := by
    rw [majoranaMatrix,← actual_massive_charge_bilinear β U h,← mul_assoc,
      ← Matrix.transpose_mul,inverse_mass h p b,Matrix.transpose_one,one_mul]
  rw [show charge = ((massive U m)⁻¹)ᵀ * majoranaMatrix U m from t.symm,ordered_mul]
  rfl

theorem raw_pair (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) (i : Slot n) :
    berezin U m (rawPair i) = (massive U m)⁻¹ i i * vacuum U m := by
  haveI := slot_nonzero n
  rw [pair_rows,← pull_charge h p b,contact_all _ _ (majorana_skew h m),basisRow_eval]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,sub_zero,orderedMatrix,
    Equiv.symm_apply_apply,Matrix.transpose_apply]
  rfl

#print axioms BoundaryWords.inverse_mass
#print axioms BoundaryWords.pull_charge
#print axioms BoundaryWords.raw_pair

end BoundaryWords
end
