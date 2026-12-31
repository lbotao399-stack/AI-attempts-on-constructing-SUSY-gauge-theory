import BoundaryWords.CentredTest
import BoundaryWords.Hermitian

/-! The finite comparison is positive, the shifted sharp matrix and the response are Hermitian, and the interface shrinks in physical units. -/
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
variable {r m η : ℝ}


def StripControl : Prop :=
  (∀ (n : ℕ) [NeZero n] (a : Fin 4) (β u : ℝ) (d : ℕ) (U : Config n),
    actionCut β β u d U = bulk a u d U + bulk a u d (mirror a U) + surface a u d U ∧
    (EvenBox n → gaugeDensity β U ≠ 0 → 0 ≤ u → |surface a u d U| ≤ 1536*u*(n:ℝ)^3) ∧
    (∀ V, alongFaces a (2*(d+1)) U V → surface a u d U = surface a u d V)) ∧
  (∀ (tr : Trajectory) (l : ℕ),
    Tendsto (fun N => tr.a N * (stripRadius tr l N:ℝ)) atTop (𝓝 0))

theorem strip_control : StripControl := by
  refine ⟨?_,shrinking⟩
  intro n inst a β u d U
  exact ⟨cut_split _ _ _ _ _,fun h e p => area_bound h e p a d,fun _ e => strip_local e u⟩

def FaceControl : Prop :=
  ∀ (tr : Trajectory) (D : Notes tr) (z : Constants), NumberData D z →
  ∀ (i : ℕ) (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
    (∀ j, Strict tr i μ δ D.G (W j)) → ∀ᶠ N in atTop,
      (shiftMatrix D i N μ W).IsHermitian ∧ ∀ u, 0 ≤ u → ∀ d,
        (faceGrid D i N μ W u d).PosSemidef ∧ (changes D i N μ W u d).IsHermitian

theorem face_control : FaceControl := by
  intro tr D z p i μ δ h k W e
  filter_upwards [physical_hermitian p h e,face_positive p h e] with N g f
  exact ⟨g.1,fun u a d => ⟨f u a d,g.2 u a d⟩⟩

#print axioms BoundaryWords.StripControl
#print axioms BoundaryWords.strip_control
#print axioms BoundaryWords.FaceControl
#print axioms BoundaryWords.face_control

end BoundaryWords
end
