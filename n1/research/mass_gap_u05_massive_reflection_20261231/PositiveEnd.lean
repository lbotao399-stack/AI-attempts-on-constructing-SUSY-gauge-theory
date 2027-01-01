import MassBridge.SoftPath

/-! The positive endpoint has the desired massive insertions and the interior action absorbed on each side. -/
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

def Joined (a : Fin 4) (F : I → Config n → Obs n)
    (A : I → I → Config n → Obs n) : Prop :=
  ∀ i j U, A i j U = order (joined a (F i) (F j) U)

def liftHalf (a : Fin 4) (m u : ℝ) (d : ℕ) (P : Config n → Obs n) :=
  absorb a u d (stretch (root m) P)

theorem lifted (h : Physical a P) (m u : ℝ) (d : ℕ) :
    Physical a (liftHalf a m u d P) :=
  absorb_physical (stretch_physical _ h) _ _

omit [Fintype I] in
theorem cost_end (he : Even n) (h : Joined a F A) (hm : m < 1) (β u : ℝ) (d : ℕ) :
    costMatrix a β u m d 1 A =
      pairedHeat a false (fun i => liftHalf a m u d (F i)) β u m := by
  ext i j
  apply integral_congr_ae
  filter_upwards with U
  change (gaugeDensity β U:ℂ) *
      (weightedSoft β u m d (A i j) U * tiltFactor (surface a u d) 1 U) =
    (gaugeDensity β U:ℂ) *
      readAt false (joined a (liftHalf a m u d (F i)) (liftHalf a m u d (F j)) U) U u m
  rw [liftHalf,liftHalf,joined_absorb,BoundaryWords.read_scale,join_restore he hm (h i j U),
    weightedSoft,mul_assoc (softValue _ _ _ _),match_factor,mul_assoc]

theorem positive_end (hn : EvenBox n) (p : ∀ i, Physical a (F i)) (h : Joined a F A)
    (hm : 0 ≤ m) (h1 : m < 1) (hb : 0 ≤ β) (hu : 0 ≤ u) (d : ℕ) :
    (responseMatrix a β u m d 1 A).PosSemidef := by
  have hp : (costMatrix a β u m d 1 A).PosSemidef := by
    rw [cost_end (box_even hn) h h1]
    exact physical_gram hn false (fun i => lifted (p i) _ _ _) hb hu _
  obtain ⟨z,hz,e⟩ := positive_cost (box_even hn) hm h1.le a β u d 1
  apply (gram_iff _).mp
  unfold responseMatrix
  simp only [e]
  exact ((gram_iff _).mpr hp).divide hz

#print axioms MassBridge.Joined
#print axioms MassBridge.liftHalf
#print axioms MassBridge.lifted
#print axioms MassBridge.cost_end
#print axioms MassBridge.positive_end

end MassBridge
end
