import ExactContacts.FluxCorner
import ExactContacts.FramedStripe

/-!
# The central crossing sign cancels in the squared trace on the actual magnetic cover
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open XuGap.MagneticGrid
open XuGap.NativePTransitions947 (Mat centralMinus)

theorem square_trace (P : Bool) (U : Config n) (x : Site n) :
    face (periodic P U) x 0 1 = 4 - traceReal (Curvature.face P U x 0 1)^2 := by
  by_cases h : corner x
  · cases P
    · rfl
    change 4 - traceReal (plaquette (seam U) x 0 1)^2 =
      4 - traceReal (plaquette (Magnetic.lift U) (Magnetic.embed x) 0 1)^2
    rw [plaquette_conversion _ _ _ _ (by decide),double_crossing _ h.1 h.2,Marked.square_eq]
    change 4 - traceReal ((-1 : Mat) * (coverSquare U x 0 1 : Mat))^2 = _
    simp [traceReal]
  rw [face,periodic_face _ _ _ h (by decide)]

theorem shifted_face (P : Bool) (U : Config n) (x : Site n) :
    face ((shift x).cfg (periodic P U)) 0 0 1 = 4 - traceReal (Curvature.face P U x 0 1)^2 := by
  rw [←square_trace,face,face,LatticeMove.Move.plaquette_cfg,shift_site,zero_add]

theorem frame_face (f : Site n → SU2) (U : Config n) (x : Site n) :
    face (TwistedVacuum.gauge ∅ f U) x 0 1 = face U x 0 1 := by
  rw [face,plaquette_trace,face]

end ExactContacts.Fluctuation
