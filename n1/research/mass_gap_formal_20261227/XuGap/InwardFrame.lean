import XuGap.InwardCoherence
import XuGap.FixedShell

/-!
# Transformation of the fixed even primitive

Only one set of Wilson data is used. The reference fields at
unit energy need no small-energy power and no second expansion.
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

structure InwardFrame (C : MultipletChart Z F) (x : Spatial) (u : WeylPair)
    (s a d b q : V) where
  v : WeylPair
  frame : SpinFrame Z u v
  y : Spatial
  positions : frame.separation x y
  f : V
  A : V
  D : V
  B : V
  Q : V
  scalar : C.HasParity false s
  current : C.HasParity true a
  velocity : C.HasParity true d
  primitive : C.HasParity false b
  point : C.HasParity false q
  scalar' : C.HasParity false f
  current' : C.HasParity true A
  velocity' : C.HasParity true D
  primitive' : C.HasParity false B
  point' : C.HasParity false Q
  scalar_law : frame.component C 0 s f
  current_law : frame.component C (3/2) a A
  velocity_law : frame.component C (1/2) d D
  primitive_law : frame.component C 2 b B
  point_law : frame.component C 2 q Q


variable {C} {q : V} (D : InwardFrame C x u s a d b q)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {cut : ℝ → E →L[ℂ] (H →L[ℂ] H)}
    (M : WilsonWord E) (fp : FinitePart)
    (hm : ∀ c, 0 < c → ∀ t, 0 ≤ t → cut c (M.field t) = C.logM x s a d b c (-t))

omit [NormedSpace ℝ E] [CompleteSpace E] in
include hm in
theorem InwardFrame.action (hx : x ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    D.frame.unitTurn 2 (fun c => cut c (M.field t))
      (fun c => C.logM D.y D.f D.A D.D D.B c (-t)) := by
  intro e
  exact SliceTurn.congr (SpinFrame.inward_turn D.positions hx D.scalar_law D.current_law
    D.velocity_law D.primitive_law D.scalar.1 D.current.1 D.velocity.1 D.primitive.1
    D.scalar'.1 D.current'.1 D.velocity'.1 D.primitive'.1 (-t) e)
    (fun c hc => (hm c hc t ht).symm) (fun _ _ => rfl)

omit [NormedSpace ℝ E] [CompleteSpace E] in
include hm in
theorem InwardFrame.axes (hx : x ≠ 0) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    D.frame.axesCut cut c (M.field t) = C.logM D.y D.f D.A D.D D.B c (-t) :=
  D.frame.recover_axes (D.action M hm hx ht)
    (MultipletChart.inward_coherent D.scalar' D.current' D.velocity' D.primitive'
      (D.positions.nonzero hx) _) hc

include hm in
theorem InwardFrame.integrated (hx : x ≠ 0) :
    D.frame.unitTurn 2 (fun c => C.full q c + cut c (M.integrated fp))
      (fun c => C.full D.Q c + D.frame.axesCut cut c (M.integrated fp)) := by
  exact D.point_law.unit.add (D.frame.transport_word M fp (A :=
    fun t c => C.logM D.y D.f D.A D.D D.B c (-t))
    (fun _ ht => D.action M hm hx ht) (fun _ _ =>
      MultipletChart.inward_coherent D.scalar' D.current' D.velocity' D.primitive'
        (D.positions.nonzero hx) _))

#print axioms XuGap.InwardFrame.action
#print axioms XuGap.InwardFrame.axes
#print axioms XuGap.InwardFrame.integrated

end XuGap
