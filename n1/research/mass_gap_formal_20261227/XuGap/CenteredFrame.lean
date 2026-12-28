import XuGap.ReferencePower
import XuGap.CurrentTypes
import XuGap.ScalarFrames
import XuGap.SegmentTurn

/-!
# Low-energy frame of the displaced fluctuation

Keep the same physical boost and the same three nonscalar reference
fields as for the uncentered segment. The current and velocity have
different weights but share the same derived energy power.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {C} {p : Bool} {s f : V} {j : ℝ} {u v : WeylPair}
  {T : SpinFrame Z u v} {m n : ℕ}

variable {a d b : V}

def SegmentTurn.fluctuation (L : SegmentTurn C x u s a d b)
    (t : ∀ g, C.contravariant g f f) (h : LowLine C f a d b) :
    LineFrame C x u f a d b :=
  have w : L.frame.component C 0 f f := by
    intro E i l
    rw [← t _ i l]
    simp [boostFactor]
  { v := L.v
    frame := L.frame
    y := L.y
    positions := L.positions
    f := f
    A := L.A
    D := L.D
    B := L.B
    lab := h
    axes := ⟨h.scalar,L.current.lowComponent h.current L.axes.current,
      L.velocity.lowComponent h.velocity L.axes.velocity,L.primitive.lowComponent h.primitive L.axes.primitive⟩
    scalar := w
    current := L.current
    velocity := L.velocity
    primitive := L.primitive }

theorem MultipletChart.axialVector.low (a : C.axialVector) (A : CapLift Z.action)
    (h : LowComponent C false f 2) (hb : b ∈ C.curlSpace)
    (x : Spatial) (u : WeylPair) :
    LowLine C f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b :=
  ⟨h, (MultipletChart.power_iff (by norm_num : (0:ℝ) ≤ 5/2)).mp
      (C.descendant_power A (a.current u)),
    (MultipletChart.power_iff (by norm_num : (0:ℝ) ≤ 5/2)).mp
      (C.descendant_power A (a.velocity _ _)),
    (MultipletChart.power_iff (by norm_num : (0:ℝ) ≤ 3)).mp (C.curl_power A hb)⟩

def SegmentTurn.scalar_frame {z : WeylPair}
    (L : SegmentTurn C x u s (F.rayCurrent u) d b) (hz : spinRay (conj z) 0 = 1)
    (m : MovingSite F x u z f (F.rayCurrent u) d b) : ScalarFrame C f u :=
  ⟨z,hz,m.first,L.v,L.frame,L.A,L.axes.current,L.current⟩

theorem spatial_normal (u : WeylPair) :
    ∃ w : Momentum, ‖w‖ = 1 ∧ w 0 = 0 ∧ ⟪w,spinRay u⟫_ℝ = 0 := by
  obtain ⟨w,h,t,k,_⟩ :=
    three_normal (EuclideanSpace.single 0 1) (spinRay u) 0
  exact ⟨w,h,by simpa [EuclideanSpace.inner_single_right] using t,k⟩

#print axioms XuGap.MultipletChart.axialVector.low
#print axioms XuGap.spatial_normal

end XuGap
