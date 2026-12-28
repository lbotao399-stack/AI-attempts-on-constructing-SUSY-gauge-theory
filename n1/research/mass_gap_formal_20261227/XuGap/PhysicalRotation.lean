import XuGap.MovingDeterminant

/-!
# A physical rotation sends both reference columns to the chosen frame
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
variable (R : PointLorentz C B)

theorem SpinKinematics.frame_rotation (B : SpinKinematics Z.action) (h : spinRay u 0 = 1) :
    ∃ g, ∀ i, B.matrix g (spinUnit i) = spinAxes u i := by
  have ha : unitSpin (spinColumn (spinAxes u)) := by
    rw [unitSpin,spinColumn_unit,spinColumn_unit,mul_comm (spinAxes u 1 0)]
    exact dottedDet_opposite h
  obtain ⟨g,hg⟩ := B.full _ ha
  exact ⟨g,fun i => by rw [hg,spinColumn_unit]⟩

theorem dottedMap_basis (i : Fin 2) (M : Module.End ℂ WeylPair) :
    dottedMap M (spinUnit i) = conj (M (spinUnit i)) := by
  have a : conj (spinUnit i) = spinUnit i := by ext k; simp [spinUnit,Pi.single_apply]
  exact (congrArg (dottedMap M) a).symm.trans (dottedMap_conj M _)

theorem SpinKinematics.referenceColumns (h : ∀ i, B.matrix g (spinUnit i) = spinAxes u i) :
    dottedMap (B.matrix g) (spinUnit 0) = conj u ∧
      dottedMap (B.matrix g) (spinUnit 1) = oppositeColumn u := by
  simp [dottedMap_basis,h,spinAxes]

theorem PointLorentz.rotate (h : ∀ i, B.matrix g (spinUnit i) = spinAxes u i) :
    ColumnRotation F u (R.act g) := by
  have e := (SpinKinematics.referenceColumns h).1
  constructor
  · intro i s
    have a := R.translate g s (spinUnit i) (spinUnit 0)
    rw [F.rightHook.direction_unit,F.rightHook.p_unit,h,e,F.rightHook.polar_direction] at a
    exact a
  · intro i
    have a := R.axial g (spinUnit i) (spinUnit 0)
    have k : F.axialState (spinUnit i,spinUnit 0) = F.J i 0 := by
      rw [PointMultiplet.axialState,PointMultiplet.axialForm,spinColumn_unit,spinColumn_unit]
      rfl
    rw [k,h,e,F.axial_eval] at a
    exact a
  intro s
  have a := R.right g (spinUnit 0) s
  rw [F.rightHook.q_unit,e] at a
  exact a

theorem PointLorentz.special (hu : spinRay u 0 = 1)
    (h : ∀ i, B.matrix g (spinUnit i) = spinAxes u i) :
    F.Special (conj u) (oppositeColumn u) (R.act g F.Bstar) := by
  apply (R.rotate h).special hu
  intro s
  have a := R.right g (spinUnit 1) s
  rw [F.rightHook.q_unit,(SpinKinematics.referenceColumns h).2] at a
  exact a

#print axioms XuGap.SpinKinematics.frame_rotation
#print axioms XuGap.dottedMap_basis
#print axioms XuGap.SpinKinematics.referenceColumns
#print axioms XuGap.PointLorentz.rotate
#print axioms XuGap.PointLorentz.special

end XuGap
