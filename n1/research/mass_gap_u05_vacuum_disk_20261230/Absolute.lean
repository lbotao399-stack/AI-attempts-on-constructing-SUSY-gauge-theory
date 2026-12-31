import SeaDisk.Physical
import BoundaryWords.SeaChord

/-! Absolute massless source readings are integrated before division, so a zero of the pointwise vacuum never removes its saturated source. -/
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
variable {S : Config n → Op n} {L : ℝ}
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {i N l c j : ℕ} {M F : ℕ → ℝ}
open LatticeDag.Ordered
variable {w : List (Slot n)} {h : ℕ} {T : Obs n}

def total (β : ℝ) (v : List (Slot n)) : ℝ :=
  ∫ U, ‖(gaugeDensity β U : ℂ) * berezin U 0 (mon v)‖ ∂linkMeasure n

theorem total_empty (he : Even n) (β : ℝ) :
    total β ([] : List (Slot n)) = ‖denominator (n:=n) β 0‖ := by
  rw [total,← sharp_total he β]
  simp only [mon_nil,berezin_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (gauge_density_nonnegative β _),seaDensity]

theorem total_upper (he : Even n) (β : ℝ) (p : 0 < m) (b : m ≤ 1)
    (v : List (Slot n)) :
    total β v ≤ ‖denominator (n:=n) β m‖ * ((Real.sqrt m)⁻¹)^v.length := by
  rw [total,← sea_integral he p b β,← integral_mul_const]
  refine integral_mono (LatticeDag.Compact.good_integrable β 0 (good_const (mon v))).norm
    ((BoundaryWords.sea_integrable _ _ _).mul_const _) fun U => ?_
  by_cases e : gaugeDensity β U = 0
  · simp [e,seaDensity]
  have t : berezin U 0 (mon v) = berezinOf (charge*overlap U) (mon v) :=
    on_original (fun _ => mon v) U
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gauge_density_nonnegative β U),
    seaDensity,mul_assoc,t]
  exact mul_le_mul_of_nonneg_left (measured_sharp he e p b v) (gauge_density_nonnegative _ _)

theorem total_lower (β : ℝ) (v : List (Slot n)) :
    ‖expect β 0 (fun _ => mon v)‖ ≤ total β v / ‖denominator (n:=n) β 0‖ := by
  rw [expect,norm_div]
  exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) (norm_nonneg _)

#print axioms SeaDisk.total
#print axioms SeaDisk.total_empty
#print axioms SeaDisk.total_upper
#print axioms SeaDisk.total_lower

end SeaDisk
end
