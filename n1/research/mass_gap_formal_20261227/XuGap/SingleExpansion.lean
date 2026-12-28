import XuGap.WilsonAxes
import XuGap.InwardCoherence
import XuGap.RayInputs

/-!
# The expansion in the second set of axes is determined

The rotation uses the laboratory Wilson coefficients unchanged.
The remainder is unitarily conjugated with no change of its norm,
and the reference energy exponent is exactly the laboratory one.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {x : Spatial} {u z : WeylPair} {s a d b : V} {c : ℝ}
    (C : MultipletChart Z F)
variable {C} {m : ℕ} {M : WilsonWord (H →L[ℂ] H)}
    (L : SegmentTurn C x u s a d b)

theorem SegmentTurn.reference (hx : x ≠ 0)
    (h : WilsonAlong J m M (C.logM x s a d b)) :
    WilsonAlong J m (M.rotate L.frame.axesBoost) (C.logM L.y L.f L.A L.D L.B) := by
  intro c hc t ht
  have hb : CoherentSlice J physicalUnit (fun c => C.logM L.y L.f L.A L.D L.B c (-t)) :=
    MultipletChart.inward_coherent L.axes.scalar L.axes.current L.axes.velocity
      L.axes.primitive (L.positions.nonzero hx) (-t)
  rw [M.rotate_field,L.frame.axesBoost.axes_restore m _ hc |>.symm,h c hc t ht]
  exact L.frame.recover_axes (L.log hx t) hb hc

variable {q : V} {L} (fp : FinitePart)

theorem SegmentTurn.from_lab (L : SegmentTurn C x u s a d b)
    (hx : x ≠ 0) (h : WilsonAlong J m M (C.logM x s a d b))
    (p : ∃ f, C.HasParity false f ∧ L.frame.component C 2 q f) :
    Nonempty (FixedPrimitive Z u (C.full q + J.restore m (M.integrated fp))) :=
  L.close fp hx h (L.reference hx h) p

#print axioms XuGap.SegmentTurn.reference
#print axioms XuGap.SegmentTurn.from_lab

end XuGap
