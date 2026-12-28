import XuGap.TensorDottedFrame

/-!
# Weights of the projected source in the physical frame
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
variable {P : PointParity R} {W : PointRotation (F.rightHook.q (spinUnit 1))}
  (h : R.Weights) {D : LeftCasimir P W}
variable (A : DottedContent D)

theorem DottedContent.return_source (s : V) :
    R.act r.rot ((A.frame r h).Y s) = D.source h s :=
  R.undo _ _

theorem DottedContent.scalar (s : V) :
    (r.cartan R W).act ((A.frame r h).Y s) = 0 := by
  apply R.injective r.rot
  rw [r.act_cartan,A.return_source,D.scalar_source,map_zero]

theorem DottedContent.odd (s : V) :
    (r.pointBoost P h).parity ((A.frame r h).Y s) = -(A.frame r h).Y s := by
  change P.sign (R.act r.rot⁻¹ (D.source h s)) = -R.act r.rot⁻¹ (D.source h s)
  rw [← P.rotate,D.odd,map_neg]

theorem DottedContent.half (s : V) :
    (r.pointBoost P h).Weight (1/2) ((A.frame r h).Y s) := by
  intro t
  change r.localAct R t _ = _
  apply R.injective r.rot
  rw [r.apply_local,map_smul,A.return_source,D.half]

theorem DottedContent.fixed (k : InvariantScalar P s) : (A.frame r h).act s = s :=
  k.fixed _

#print axioms XuGap.DottedContent.return_source
#print axioms XuGap.DottedContent.scalar
#print axioms XuGap.DottedContent.odd
#print axioms XuGap.DottedContent.half
#print axioms XuGap.DottedContent.fixed

end XuGap
