import PhysicalSector.Partition
import LatticeDag.PeriodicAlgebra
import XuGap.ActualU1SourceWellDefinedU01

/-! Continuity of both actual weighted vacuum factors, also at zero mass. -/
noncomputable section
open LatticeGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1SourceWellDefinedU01
namespace PhysicalSector

theorem vacuum_continuous (n : ℕ) [NeZero n] (β m : ℝ) :
    Continuous (fun U : Config n => (gaugeDensity β U : ℂ) * vacuum U m) ∧
    Continuous (fun U : Config n => (Magnetic.gaugeDensity β U : ℂ) * Magnetic.berezin U m 1) := by
  simp_rw [← fieldWord_empty]
  exact ⟨actual_weighted_word_continuous β m 0 _ continuous_const
      (XuGap.ActualU1AdmittedPolarityU01.actual_slack_admitted β),
    LatticeDag.Periodic.berezin_continuous β m 1⟩

#print axioms PhysicalSector.vacuum_continuous
end PhysicalSector
