import MassBridge.SignedProbe

/-! A one-sided bound for the signed difference suffices, with no estimate of its negative part. -/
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

theorem direction (hn : EvenBox n) (p : ∀ i, Physical a (F i)) (h : Joined a F A)
    (g : ∀ x y, A x y ∈ Good n)
    (hm : 0 ≤ m) (h1 : m < 1) (hb : 0 ≤ β) (hu : 0 ≤ u) (hr : 0 ≤ r)
    (c : Fin k → ℂ) (e : signedMass a β u m d A c (surface a u d) ≤ r) :
    upperTest (motion a β u m d A (surface a u d)) c r := by
  apply upper_real _ hr e
  have v := real_response hn p h hm h1 hb hu d
  rw [along_eq (box_even hn) hm h1.le g,quadratic_difference,Complex.sub_im,v,v,sub_self]

theorem direct_close (hn : EvenBox n) (p : ∀ i, Physical a (F i)) (h : Joined a F A)
    (g : ∀ x y, A x y ∈ Good n)
    (hm : 0 ≤ m) (h1 : m < 1) (hb : 0 ≤ β) (hu : 0 ≤ u) (hr : 0 ≤ r)
    (c : Fin k → ℂ) (e : signedMass a β u m d A c (surface a u d) ≤ r)
    {M : Fin k → Fin k → ℂ} {b : ℝ} (p₀ : 0 ≤ b) (p₁ : b ≤ 2)
    (q : ∀ x y, ‖M x y - (b:ℂ) * responseMatrix a β u m d 0 A x y‖ ≤ r) :
    CloseForm M c ((price c+2)*r) := by
  refine close_above ((gram_iff _).mpr (positive_end hn p h hm h1 hb hu d)) p₀ p₁ ?_
    c (direction hn p h g hm h1 hb hu hr c e)
  intro x y
  rw [along_eq (box_even hn) hm h1.le g,sub_sub_cancel]
  exact q x y

#print axioms MassBridge.direction
#print axioms MassBridge.direct_close

end MassBridge
end
