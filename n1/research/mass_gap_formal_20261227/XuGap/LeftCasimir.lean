import XuGap.PointSplit

/-!
# Left scalars of the finite Lorentz tensor representation

The dotted variation is a left scalar. The zero eigenspace of the
left Casimir consists of left scalars. The Cartan generator is the
one in the point rotation Ward identity.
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

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)

structure LeftCasimir (P : PointParity R)
    (W : PointRotation (F.rightHook.q (spinUnit 1))) where
  op : Module.End ℂ V
  spectrum : TensorSpectrum op
  rotate : ∀ g v, op (R.act g v) = R.act g (op v)
  grade : ∀ v, P.sign (op v) = op (P.sign v)
  dotted : ∀ d v, F.rightHook.q d (op v) = op (F.rightHook.q d v)
  scalar : ∀ v, (∀ g, R.act g v = v) → op v = 0
  trivial : ∀ v, op v = 0 → W.act v = 0
  cartan : ReferenceCartan W

variable {P : PointParity R} {W : PointRotation (F.rightHook.q (spinUnit 1))}
  (h : R.Weights) (D : LeftCasimir P W)

def LeftCasimir.left : Module.End ℂ V := D.spectrum.project 0

def LeftCasimir.source : Module.End ℂ V :=
  P.negative.comp ((h.slice (1/2)).comp D.left)

def LeftCasimir.target : Module.End ℂ V :=
  P.positive.comp ((h.slice 0).comp D.left)

theorem LeftCasimir.left_zero (s : V) : D.op (D.left s) = 0 := by
  simpa only [zero_smul] using (D.spectrum.part 0 s).1

theorem LeftCasimir.project (s : V) :
    F.rightHook.q (spinUnit 1) (D.source h s) = D.target h (F.rightHook.q (spinUnit 1) s) := by
  simp only [LeftCasimir.source,LeftCasimir.target,LeftCasimir.left,LinearMap.comp_apply]
  rw [P.switch,h.charge,D.spectrum.commute _ (D.dotted _)]

theorem LeftCasimir.zero (s : V) : D.op (D.source h s) = 0 := by
  have e : ∀ v, D.op (R.pull 1 v) = R.pull 1 (D.op v) := D.rotate _
  simp only [LeftCasimir.source,LinearMap.comp_apply]
  rw [P.odd_commute _ D.grade,PointLorentz.Weights.slice,h.spectrum.commute _ e,
    D.left_zero,map_zero,map_zero]

theorem LeftCasimir.odd (s : V) : P.sign (D.source h s) = -D.source h s :=
  P.project_odd _

#print axioms XuGap.LeftCasimir.left_zero
#print axioms XuGap.LeftCasimir.project
#print axioms XuGap.LeftCasimir.zero
#print axioms XuGap.LeftCasimir.odd

end XuGap
