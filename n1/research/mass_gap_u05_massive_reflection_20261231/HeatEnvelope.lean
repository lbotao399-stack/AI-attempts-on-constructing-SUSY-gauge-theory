import MassBridge.SegmentError

/-! The sharp and smooth kernels use the same mass t throughout [0,m]. The reference sea at m absorbs the small singular values. -/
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

omit [NeZero n] in
theorem heat_loss (p : 0 < m) (z : narrow n m u) :
    loss (drift n m (Real.exp (-u))) ≤ 2 * pairError n m u := by
  have q := pairError_nn n p u
  have e : |pairError n m u| ≤ 1/2 := by
    rw [abs_of_nonneg q]
    unfold narrow at z
    linarith
  have a : Real.exp (pairError n m u) ≤ 2 := by linarith [(abs_le.mp (exp_small e)).2]
  exact mul_le_mul_of_nonneg_right a q

theorem heat_envelope (hn : EvenBox n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (v : 0 ≤ t) (w : t ≤ m)
    (a : 0 ≤ u) (hd : deep u d) (z : narrow n m u)
    (P : Config n → Obs n) :
    ‖weightedSoft β u t d P U - sharpValue P t U‖ ≤
      envelope U m (P U) * (14 * pairError n m u) := by
  have he := box_even hn
  have j : ‖withMass (smooth U u) t - massive U t‖ ≤ Real.exp (-u) := by
    apply (massive_error h a t).trans
    rw [abs_of_nonneg (sub_nonneg.mpr (w.trans b))]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (sub_le_self _ v)
  rw [weightedSoft,sharp_eq,softValue]
  apply tilted_error (envelope_nn _ _ _) (pairError_nn _ p _)
    (factor_pair hn h p b a hd z β) (segment_env he h p b v w _)
  exact (segment_perturbation he h p b v w j _).trans
    (mul_le_mul_of_nonneg_left (heat_loss p z) (envelope_nn _ _ _))

#print axioms MassBridge.heat_loss
#print axioms MassBridge.heat_envelope

end MassBridge
end
