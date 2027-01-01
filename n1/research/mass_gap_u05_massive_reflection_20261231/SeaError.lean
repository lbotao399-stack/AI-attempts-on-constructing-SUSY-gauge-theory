import MassBridge.HeatEnvelope

/-! An integrated error and explicit heat time with t=m, including the vacuum itself. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords ThermalWords BoundaryWords
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {U : Config n}
variable {β u m s r t η : ℝ} {a : Fin 4} {d : ℕ}
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open XuGap.OriginalMeasure XuGap.ActualU1SignScalarU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open SeaDisk
variable {A : Op n}

theorem sea_error (hn : EvenBox n) (g : P ∈ Good n) (p : 0 < m) (b : m ≤ 1)
    (v : 0 ≤ t) (w : t ≤ m) (a : 0 ≤ u) (hd : deep u d) (z : narrow n m u) (β : ℝ) :
    ‖linkRead β (weightedSoft β u t d P) - linkRead β (sharpValue P t)‖ ≤
      seaCost β m P * (14 * pairError n m u) := by
  rw [linkRead,linkRead,seaCost,← integral_sub
    (show SummableLinks β (weightedSoft β u t d P) from summable_links (continuous_soft g β u t d))
    (show SummableLinks β (sharpValue P t) from
      LatticeDag.Compact.good_integrable β t g),← integral_mul_const]
  apply norm_integral_le_of_norm_le ((seaCost_int g β m).mul_const _)
  apply Eventually.of_forall
  intro U
  dsimp only
  by_cases h : gaugeDensity β U = 0
  · simp [seaDensity,h]
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (gauge_density_nonnegative β U),seaDensity,mul_assoc,mul_assoc,
    ← mul_assoc ‖vacuum U m‖]
  exact mul_le_mul_of_nonneg_left (heat_envelope hn h p b v w a hd z P)
    (gauge_density_nonnegative β U)


theorem same_time (hn : EvenBox n) (g : P ∈ Good n) (p : 0 < m) (b : m ≤ 1)
    (hd : deep u d) (e : 0 < η) (hu : referenceTime β m η P ≤ u) :
    ‖linkRead β (weightedSoft β u m d P) - linkRead β (sharpValue P m)‖ ≤ η := by
  obtain ⟨a,z,q⟩ := reference_ready p e hu
  exact (sea_error hn g p b p.le le_rfl a hd z _).trans q

#print axioms MassBridge.sea_error
#print axioms MassBridge.same_time

end MassBridge
end
