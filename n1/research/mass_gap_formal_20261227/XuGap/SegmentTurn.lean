import XuGap.SegmentField

/-!
# The boost law for each uncentered radial word before subtraction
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

structure SegmentTurn (C : MultipletChart Z F) (x : Spatial) (u : WeylPair)
    (s a d b : V) where
  v : WeylPair
  frame : SpinFrame Z u v
  y : Spatial
  positions : frame.separation x y
  f : V
  A : V
  D : V
  B : V
  lab : LocalLine C s a d b
  axes : LocalLine C f A D B
  scalar : frame.component C 0 s f
  current : frame.component C (3/2) a A
  velocity : frame.component C (1/2) d D
  primitive : frame.component C 2 b B

variable (L : SegmentTurn C x u s a d b)

theorem SpinFrame.separation.mul (k : T.separation x y) (r : ℝ) :
    T.separation (r • x) (r • y) := by
  intro E
  rw [map_smul,map_smul,k E,map_smul]

theorem SegmentTurn.plain (hx : x ≠ 0) (hr : 0 < r) :
    L.frame.weight 2 (C.plainM (r • x) s a d b) (C.plainM (r • L.y) L.f L.A L.D L.B) := by
  have k := L.positions.mul r
  have h := smul_ne_zero hr.ne' hx
  have h₁ := L.primitive.pair L.scalar k h L.lab.primitive.1 L.lab.scalar.1
    L.axes.primitive.1 L.axes.scalar.1 0
  have h₂ := L.scalar.pair L.primitive k h L.lab.scalar.1 L.lab.primitive.1
    L.axes.scalar.1 L.axes.primitive.1 0
  have h₃ := L.velocity.pair L.current k h L.lab.velocity.1 L.lab.current.1
    L.axes.velocity.1 L.axes.current.1 0
  have h₄ := L.current.pair L.velocity k h L.lab.current.1 L.lab.velocity.1
    L.axes.current.1 L.axes.velocity.1 0
  norm_num at h₁ h₂ h₃ h₄
  exact (h₁.sub h₂).add (h₃.add h₄)

theorem SegmentTurn.log (hx : x ≠ 0) (t : ℝ) :
    L.frame.unitTurn 2 (fun c => C.logM x s a d b c (-t))
      (fun c => C.logM L.y L.f L.A L.D L.B c (-t)) := by
  have k : L.frame.unitTurn 2 (C.lineM x s a d b (Real.exp (-t)))
      (C.lineM L.y L.f L.A L.D L.B (Real.exp (-t))) := by
    rw [← C.plainM_at,← C.plainM_at]
    exact L.plain hx (Real.exp_pos _) physicalUnit
  exact k.scale (Real.exp (-t) : ℂ)

#print axioms XuGap.SpinFrame.separation.mul
#print axioms XuGap.SegmentTurn.plain
#print axioms XuGap.SegmentTurn.log

end XuGap
