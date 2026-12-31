import MassBridge.PositiveEnd

/-! The massive separated comparison has a real quadratic form at every intermediate tilt. -/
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
open LatticeMove
open XuGap.ActualU2SpinReality XuGap.ActualU1AdmittedPolarityU01
variable {c : ℂ} {X Y : Obs n}
variable {I : Type} [Fintype I]
variable {F : I → Config n → Obs n} {A : I → I → Config n → Obs n}

omit [Fintype I] in
theorem cost_stage (he : Even n) (h : Joined a F A) (hm : m < 1) (β u : ℝ) (d : ℕ) (s : ℝ) :
    costMatrix a β u m d s A =
      markedMatrix a (reweight β u d s) false (fun i => liftHalf a m (s*u) d (F i)) β u m := by
  funext i j
  unfold costMatrix moment linkRead markedMatrix
  apply integral_congr_ae
  filter_upwards with U
  rw [liftHalf,liftHalf,joined_absorb,BoundaryWords.read_scale,join_restore he hm (h i j U),
    weightedSoft,mul_assoc (softValue _ _ _ _),path_factor]
  ring

theorem real_response (hn : EvenBox n) (p : ∀ i, Physical a (F i)) (h : Joined a F A)
    (hm : 0 ≤ m) (h1 : m < 1) (hb : 0 ≤ β) (hu : 0 ≤ u) (d : ℕ) (s : ℝ) (c : I → ℂ) :
    (quadratic c (responseMatrix a β u m d s A)).im = 0 := by
  obtain ⟨z,hz,e⟩ := positive_cost (box_even hn) hm h1.le a β u d s
  have y := physical_real hn (fun i => lifted (p i) m (s*u) d)
    (reweight_mark a β u d s) hb hu false m c
  unfold responseMatrix
  rw [quadratic_div,e,Complex.div_im,cost_stage (box_even hn) h h1,y,Complex.ofReal_im]
  ring

#print axioms MassBridge.cost_stage
#print axioms MassBridge.real_response

end MassBridge
end
