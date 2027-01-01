import SeaDisk.Drift
import BoundaryWords.ReferenceIntegral

/-! The envelope works for all polynomial observables, including contact terms at every degree. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}
open XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SourceWellDefinedU01
open TwistedVacuum PairedWords
variable {P : Config n → Obs n}

theorem perturb_env (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (q : ‖A-overlap U‖ ≤ r) (w : Obs n) :
    ‖berezinOf (charge*A) w - berezinOf (charge*overlap U) w‖ ≤
      envelope U m w * loss (drift n m r) := by
  rw [coeff_read A,coeff_read (overlap U),← Finset.sum_sub_distrib,
    envelope,weighted,Finset.mul_sum,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← mul_sub,norm_mul,mul_left_comm ‖vacuum U m‖,mul_assoc,mul_assoc,
    berezinOf_mon,berezinOf_mon]
  exact mul_le_mul_of_nonneg_left (perturb_rows he h p b q l.toList.get) (norm_nonneg _)

def inserted (S : Config n → Op n) (P : Config n → Obs n) (U : Config n) :=
  berezinOf (charge*S U) (P U)

theorem on_empty (S : Config n → Op n) (U : Config n) :
    inserted S 1 U = bare (S U) := by
  rw [inserted,Pi.one_apply,← mon_nil,berezinOf_mon]
  rfl

theorem on_original (P : Config n → Obs n) (U : Config n) :
    sharpValue P 0 U = berezinOf (charge*overlap U) (P U) := by
  rw [sharp_eq]
  simp [massive,ThermalWords.Tested]

#print axioms SeaDisk.perturb_env
#print axioms SeaDisk.inserted
#print axioms SeaDisk.on_empty
#print axioms SeaDisk.on_original

end SeaDisk
end
