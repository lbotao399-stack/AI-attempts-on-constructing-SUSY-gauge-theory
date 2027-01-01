import MassBridge.RealResponse

/-! Connected responses on both interfaces with the sea normalization included in the derivative. -/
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
variable {A : Fin k → Fin k → Config n → Obs n} {F : Fin k → Config n → Obs n}
variable {c' : Fin k → ℂ}

def motion (a : Fin 4) (β u m : ℝ) (d : ℕ)
    (A : Fin k → Fin k → Config n → Obs n) (L : Config n → ℝ) (x y : Fin k) :=
  connected β (surface a u d) (weightedSoft β u m d (A x y))
    (weightedSoft β u m d (1 : Config n → Obs n)) L

def signedMass (a : Fin 4) (β u m : ℝ) (d : ℕ)
    (A : Fin k → Fin k → Config n → Obs n) (c : Fin k → ℂ) (L : Config n → ℝ) :=
  (quadratic c (fun x y => motion a β u m d A L x y)).re

theorem along_eq (he : Even n) (hm : 0 ≤ m) (h1 : m ≤ 1)
    (g : ∀ x y, A x y ∈ Good n) (a : Fin 4) (β u : ℝ) (d : ℕ) :
    motion a β u m d A (surface a u d) =
      fun x y => responseMatrix a β u m d 1 A x y - responseMatrix a β u m d 0 A x y := by
  funext x y
  have t := integrated_covariance (β:=β) (surface_cont (n:=n) a u d)
    (continuous_soft (g x y) β u m d)
    (continuous_soft (good_const 1) β u m d) (cost_ne he hm h1 a β u d)
  simpa only [motion,connected,marked,covariance,ratio,responseMatrix,costMatrix,costVac] using t

#print axioms MassBridge.motion
#print axioms MassBridge.signedMass
#print axioms MassBridge.along_eq

end MassBridge
end
