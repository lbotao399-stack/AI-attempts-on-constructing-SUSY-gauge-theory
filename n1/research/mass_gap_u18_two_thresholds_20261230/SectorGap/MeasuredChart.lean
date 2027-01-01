import SectorGap.ScalarUnits
import XuGap.ScalarSource
import XuGap.MixedAction
import XuGap.VectorSlot
import XuGap.LowLinear
import XuGap.AxialWeight
import XuGap.PhysicalCircle

/-!
# Physical labels in the new scalar units

The group, grading, Hilbert space, resolution, test maps and smearing
are fixed. Normalizing the chiral scalar also normalizes the one-form
and the ray current. The even stress operator is left alone.
-/

noncomputable section
open XuGap MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace SectorGap.Units

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} {q : ℂ} (hq : q ≠ 0)
    {s a d b l : V} {x : Spatial} {u z : WeylPair}

def chart (hq : q ≠ 0) (C : MultipletChart Z F) :
    MultipletChart Z (multiplet hq F) where
  test := C.test
  label := C.label
  sample := C.sample

theorem source (g : ScalarSource C s l) :
    ScalarSource (chart hq C) (q • s) l where
  scalar := g.scalar.scale q
  identity := g.identity
  smears t := by
    change F.smear t false (q • s) = q • (F.fz t).scalar
    rw [map_smul,g.smears]
  constant := g.constant
  unit := g.unit
  invariant := by
    intro r i j
    change C.point (q • s) i j = C.point (q • s) _ _
    rw [C.point_scale,C.point_scale,g.invariant r i j]

section
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}

def lorentz (hq : q ≠ 0) (R : PointLorentz C B) : PointLorentz (chart hq C) B where
  act := R.act
  field := R.field
  axial := R.axial
  left := R.left
  right := R.right
  charge := R.charge

def parity (hq : q ≠ 0) (P : PointParity R) : PointParity (lorentz hq R) where
  sign := P.sign
  test := P.test
  label := P.label
  rotate := P.rotate

end

theorem ray (F : PointMultiplet Z.fields.susy V τ) (u : WeylPair) :
    (multiplet hq F).rayCurrent u = q • F.rayCurrent u := by
  change (-1 / (2 * (F.cX / q))) • onRay F.rightHook.currentForm u =
    q • ((-1 / (2 * F.cX)) • onRay F.rightHook.currentForm u)
  rw [coefficient hq,smul_smul]

theorem form (F : PointMultiplet Z.fields.susy V τ) (w : Momentum) (u : WeylPair) :
    (multiplet hq F).oneForm w u = q • F.oneForm w u := by
  have e (A : Fin 2 → V) : spinColumn (fun i => q • A i) u = q • spinColumn A u := by
    simp only [spinColumn,spinEval,LinearMap.coe_mk,AddHom.coe_mk]
    module
  simp only [PointMultiplet.oneForm,show (multiplet hq F).cX = F.cX / q from rfl,
    coefficient hq,mul_smul]
  exact e _

theorem speed {F : PointMultiplet Z.fields.susy V τ} (x : Spatial) (s : V) (q : ℂ) :
    F.speed physicalUnit x (q • s) = q • F.speed physicalUnit x s := by
  rw [PointMultiplet.speed,PointMultiplet.speed,← F.vectorEnd_apply,← F.vectorEnd_apply,map_smul]

theorem moving (m : MovingSite F x u z s a d b) :
    MovingSite (multiplet hq F) x u z (q • s) (q • a) (q • d) (q • b) := by
  refine ⟨m.scalar.scale q,m.current.scale q,m.velocity.scale q,m.primitive.scale q,?_,?_,?_,?_⟩
  · change F.rightHook.q z (q • s) = 0
    rw [map_smul,m.closed,smul_zero]
  · change F.rightHook.q z (q • a) = F.rightHook.direction (q • s) u (conj u)
    rw [map_smul,HookFrame.direction_scale,m.first]
  · change F.rightHook.q z (q • d) = F.speed physicalUnit x (q • s)
    rw [map_smul,speed,m.along]
  · change F.speed physicalUnit x (q • a) =
      F.rightHook.direction (q • d) u (conj u) + F.rightHook.q z (q • b)
    rw [speed,HookFrame.direction_scale,map_smul,m.curl,smul_add]

theorem low {p : Bool} {r : ℝ} (g : LowComponent C p s r) :
    LowComponent (chart hq C) p (q • s) r :=
  ⟨(g.scale q).parity,g.weight,(g.scale q).low⟩

theorem line_low (g : LowLine C s a d b) : LowLine (chart hq C) (q • s) (q • a) (q • d) (q • b) :=
  ⟨low hq g.scalar,low hq g.current,low hq g.velocity,low hq g.primitive⟩

def line (hq : q ≠ 0) (t : LineFrame C x u s a d b) :
    LineFrame (chart hq C) x u (q • s) (q • a) (q • d) (q • b) where
  v := t.v
  frame := t.frame
  y := t.y
  positions := t.positions
  f := q • t.f
  A := q • t.A
  D := q • t.D
  B := q • t.B
  lab := line_low hq t.lab
  axes := line_low hq t.axes
  scalar := t.scalar.scale q
  current := t.current.scale q
  velocity := t.velocity.scale q
  primitive := t.primitive.scale q

end SectorGap.Units

#print axioms SectorGap.Units.source
#print axioms SectorGap.Units.parity
#print axioms SectorGap.Units.ray
#print axioms SectorGap.Units.form
#print axioms SectorGap.Units.moving
#print axioms SectorGap.Units.line
