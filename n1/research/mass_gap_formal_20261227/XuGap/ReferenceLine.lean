import XuGap.SingleExpansion
import XuGap.ScalarFrame

/-!
# The inward and outward fields in a single frame

At boost parameter one, coherence determines the rotated compression.
The same four low-energy bounds work on the two sides with the same
constants. The fixed scalar subtraction is only used on the outer line.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable {one s f a d b : V} {u y : WeylPair} {T : SpinFrame Z u y}
    {x : Spatial} {p : Bool} {j Δ : ℝ}

theorem SpinFrame.component.low (h : T.component C j s f)
    (k : LowComponent C p s Δ) (r : C.HasParity p f) :
    LowComponent C p f Δ := by
  obtain ⟨K,hK⟩ := k.low
  refine ⟨r,k.weight,K,fun E he hu => ?_⟩
  rw [← T.recover_axes h.fixed (C.full_coherent f) he]
  exact (T.axesBoost.axes_contract _ _).trans (hK E he hu)

def SpinFrame.line (T : SpinFrame Z u y) {w : Spatial} {A D B : V}
    (h : T.separation x w)
    (k : LowLine C s a d b) (r : LocalLine C f A D B)
    (hs : T.component C 0 s f) (ha : T.component C (3/2) a A)
    (hd : T.component C (1/2) d D) (hb : T.component C 2 b B) :
    LineFrame C x u s a d b where
  v := y
  frame := T
  y := w
  positions := h
  f := f
  A := A
  D := D
  B := B
  lab := k
  axes := ⟨hs.low k.scalar r.scalar,ha.low k.current r.current,
    hd.low k.velocity r.velocity,hb.low k.primitive r.primitive⟩
  scalar := hs
  current := ha
  velocity := hd
  primitive := hb

variable (k : ScalarIdentity F one) (h : C.normalizedUnit one) {v : ℂ}
    (L : LineFrame C x u (s-v • one) a d b)

def LineFrame.segment (L : LineFrame C x u (s-v • one) a d b)
    (k : ScalarIdentity F one) (h : C.normalizedUnit one) : SegmentTurn C x u s a d b where
  v := L.v
  frame := L.frame
  y := L.y
  positions := L.positions
  f := L.f+v • one
  A := L.A
  D := L.D
  B := L.B
  lab := ⟨by simpa only [sub_add_cancel] using
    L.lab.scalar.parity.add ((C.unit_parity k h).scale v),
    L.lab.current.parity,L.lab.velocity.parity,L.lab.primitive.parity⟩
  axes := ⟨L.axes.scalar.parity.add ((C.unit_parity k h).scale v),
    L.axes.current.parity,L.axes.velocity.parity,L.axes.primitive.parity⟩
  scalar := L.scalar.restore_scalar k h v
  current := L.current
  velocity := L.velocity
  primitive := L.primitive

include k h L in
theorem LineFrame.reference {M : WilsonWord (H →L[ℂ] H)} {m : ℕ}
    (hx : x ≠ 0) (w : WilsonAlong J m M (C.logM x s a d b)) :
    WilsonAlong J m (M.rotate L.frame.axesBoost)
      (C.logM L.y (L.f+v • one) L.A L.D L.B) :=
  (L.segment k h).reference hx w

#print axioms XuGap.SpinFrame.component.low
#print axioms XuGap.LineFrame.reference

end XuGap
