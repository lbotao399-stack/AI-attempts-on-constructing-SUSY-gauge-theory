import XuGap.SegmentIntegral

/-!
# The sum of the local and integrated primitives at unit separation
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


variable {C} {s a d b f w : V} {u v : WeylPair} {p : Bool} {r t c j : ℝ}
    {T : SpinFrame Z u v}

variable (L : SegmentTurn C x u s a d b) (P : FinitePart)
  {M M' : WilsonWord (H →L[ℂ] H)} {m n : ℕ}

def SegmentTurn.finish (hx : x ≠ 0)
    (h : WilsonAlong J m M (C.logM x s a d b))
    (k : WilsonAlong J n M' (C.logM L.y L.f L.A L.D L.B))
    (ha : C.HasParity false f) (hw : L.frame.component C 2 w f) :
    FixedPrimitive Z u (C.full w + J.restore m (M.integrated P)) where
  v := L.v
  frame := L.frame
  r := 1+‖L.y‖
  reference := C.full f + J.restore n (M'.integrated P)
  original := CoherentSlice.add (C.full_coherent w) (J.restore_coherent m _)
  rotated := CoherentSlice.add (C.full_coherent f) (J.restore_coherent n _)
  inner := (ha.inner (by positivity : 0 < 1+‖L.y‖) L.v).limit.add
    (k.local_inner P L.frame.axes fun _ ht =>
      L.axes.interval (L.positions.nonzero hx) L.frame.axes ht)
  weight := hw.fixed.add (h.turn k P fun t _ => L.log hx t)

theorem SegmentTurn.close (hx : x ≠ 0)
    (h : WilsonAlong J m M (C.logM x s a d b))
    (k : WilsonAlong J n M' (C.logM L.y L.f L.A L.D L.B))
    (a₀ : ∃ f, C.HasParity false f ∧ L.frame.component C 2 w f) :
    Nonempty (FixedPrimitive Z u (C.full w + J.restore m (M.integrated P))) := by
  obtain ⟨_,ha,hw⟩ := a₀
  exact ⟨L.finish P hx h k ha hw⟩

#print axioms XuGap.SegmentTurn.close

end XuGap
