import XuGap.TensorDottedSpin

/-!
# Rotating the common linear column and the higher components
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

theorem DottedContent.column (s : V) :
    R.act r.rot⁻¹ ((A.spin h).first s) = (A.spin h).fundamental s (conj u) := by
  have e := (A.covariant 1 0 (D.source h s)) r.rot⁻¹ (spinUnit 0)
  rw [← dottedOne_power,dottedOne_zero,(SpinKinematics.referenceColumns r.reverse).1,
    ← dottedOne_power] at e
  exact e

def DottedContent.frame :
    DottedFrame (A.spin h) (conj u) (F.rightHook.q (oppositeColumn u)) where
  act := R.act r.rot⁻¹
  rotate := by
    intro s
    change _ = R.act r.rot⁻¹ (F.rightHook.q (spinUnit 1) s)
    rw [R.right,(SpinKinematics.referenceColumns r.reverse).2]
  commute := A.rotate _
  column := A.column r h

theorem DottedContent.copies : (A.frame r h).copies C B := by
  intro k s
  let i : Fin (2*k+3+1) := ⟨k+1,by omega⟩
  let G := A.blocks (2*k+3) i (D.source h s)
  have a : PureDotted R G := A.covariant _ _ _
  exact ⟨G,a.tensor (A.parity _ _ _),
    a.stable r.rot⁻¹ (LinearMap.mem_range_self G (dottedBasis _ i))⟩

theorem DottedContent.terms (s : V) :
    ∀ j, C.dottedTerm j ((A.frame r h).act ((A.spin h).component j s)) :=
  (A.copies r h).terms R.aligned s

#print axioms XuGap.DottedContent.column
#print axioms XuGap.DottedContent.copies
#print axioms XuGap.DottedContent.terms

end XuGap
