import BoundaryWords.RealForm
import BoundaryWords.MarkedEntry
import BoundaryWords.Reading

/-! Reality for a marked polynomial matrix is independent of any source normalization. -/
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
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
variable {m : ℝ} {w : Config n → ℝ} {b : Bool}
variable {X : I → Config n → Obs n}

def markedMatrix (a : Fin 4) (w : Config n → ℝ) (b : Bool)
    (X : I → Config n → Obs n) (β u m : ℝ) (i j : I) :=
  ∫ U, (w U:ℂ) * ((gaugeDensity β U:ℂ) *
    readAt b (joined a (X i) (X j) U) U u m) ∂linkMeasure n

theorem physical_real (hn : EvenBox n) (p : ∀ i, Physical a (X i)) (hw : SymmetricMark a w)
    (hb : 0 ≤ β) (hu : 0 ≤ u) (b : Bool) (m : ℝ) (c : I → ℂ) :
    (quadratic c (markedMatrix a w b X β u m)).im = 0 := by
  choose J ins O legal read using fun j => assemble hn (p j) b
  letI := ins
  have e : markedMatrix a w b X β u m =
      fun i j => markedPair w (embed b (O i)) (embed b (O j)) β u m := by
    funext i j
    rw [weighted_entry hn hw b (O i) (O j)]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [(read i _ U).2,(read j _ U).1,← map_mul (readObs _ b)]
    rfl
  rw [e]
  exact marked_real hn (fun i => admits (legal i)) hw hb hu m c

#print axioms BoundaryWords.markedMatrix
#print axioms BoundaryWords.physical_real

end BoundaryWords
end
