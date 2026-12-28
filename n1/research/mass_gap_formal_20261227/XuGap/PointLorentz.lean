import XuGap.SpinBrackets

/-!
# One Lorentz action on the multiplet and the physical charge

Translation covariance of each polarized derivative follows from the
two charge intertwiners. The same spin matrix acts on the supercharge
on the common smooth domain.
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

structure PointLorentz (C : MultipletChart Z F) (B : SpinKinematics Z.action) where
  act : Λ →* Module.End ℂ V
  field : ∀ g v, C.contravariant g v (act g v)
  axial : ∀ g u d, act g (F.axialState (u,d)) =
    F.axialState (B.matrix g u,dottedMap (B.matrix g) d)
  left : ∀ g u v, act g (F.leftHook.q u v) = F.leftHook.q (B.matrix g u) (act g v)
  right : ∀ g u v, act g (F.rightHook.q u v) =
    F.rightHook.q (dottedMap (B.matrix g) u) (act g v)
  charge : ∀ g u x, Z.coreQ (B.matrix g u) (Z.action.transform g x) =
    Z.action.transform g (Z.coreQ u x)

variable (R : PointLorentz C B)

include R in
theorem PointLorentz.current : C.axialCovariance B := by
  rintro g ⟨u,d⟩
  exact (R.axial g u d) ▸ R.field g _

theorem PointLorentz.translate (g : Λ) (s : V) (u d : WeylPair) :
    R.act g (F.rightHook.direction s u d) =
      F.rightHook.direction (R.act g s) (B.matrix g u) (dottedMap (B.matrix g) d) := by
  have e := congrArg (R.act g) (F.mixed_both u d s)
  rw [map_add,R.right,R.left,R.left,R.right,F.mixed_both,map_smul] at e
  linear_combination (norm := module) (1/2:ℂ) • e.symm

theorem PointLorentz.turn {E j : ℝ} (h : b = boostFactor E j • R.act g a) :
    PointTurn C g (boostFactor E j) a b := by
  intro x y
  rw [h,C.point_scale,← R.field]

#print axioms XuGap.PointLorentz.current
#print axioms XuGap.PointLorentz.translate
#print axioms XuGap.PointLorentz.turn

end XuGap
