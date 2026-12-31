import BoundaryWords.RealAxis

/-! The normalized sharp form on the shifted plane is exactly real at each sufficiently fine cutoff. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}

theorem precise_real (p : NumberData D z) (hd : 0 < δ)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) :
    ∀ᶠ N in atTop, ∀ c, (quadratic c (shiftMatrix D i N μ W)).im = 0 := by
  filter_upwards [boxes tr i,changes_real p hd hw,face_positive p hd hw] with N hn h g c
  refine zero_imaginary c ?_
  intro r hr
  obtain ⟨u,t,hu⟩ := ((covers_grid D i N μ W r).and (eventually_ge_atTop 0)).exists
  obtain ⟨d,b⟩ := t.exists
  obtain ⟨v,_,e⟩ := vacuumRatio_real hn (tr.β i N) u d
  refine real_estimate c v ((gram_iff _).mpr (g u hu d)) (h u hu d c) ?_
  intro x y
  rw [← e]
  exact face_error hn b hr x y

#print axioms BoundaryWords.precise_real

end BoundaryWords
end
