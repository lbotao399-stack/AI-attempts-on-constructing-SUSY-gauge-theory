import XuGap.HalfComponents

/-!
# The dotted frame package from the two Casimirs and tensor coordinates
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

def DottedContent.linearColumn : V →ₗ[ℂ] WeylPair →ₗ[ℂ] V where
  toFun v := (A.blocks 1 0 (D.source h v)).comp dottedOne
  map_add' := by intro v w; ext d; simp
  map_smul' := by intro c v; ext d; simp

theorem DottedContent.first_spin (v : V) :
    A.op (A.plus 0 v) = (3/4:ℂ) • A.plus 0 v := by
  have q := A.casimir 1 0 v (dottedBasis 1 0)
  norm_num at q
  exact q

theorem DottedContent.high_spin (k : ℕ) (v : V) :
    A.op (A.plus (k+1) v) = (((k:ℂ)+3/2)*((k:ℂ)+5/2)) • A.plus (k+1) v := by
  let i : Fin (2*k+3+1) := ⟨k+1,by omega⟩
  have q := A.casimir (2*k+3) i v (dottedBasis (2*k+3) i)
  rw [show (↑(2*k+3):ℂ)/2 = k + 3/2 by push_cast; ring,
    show (k:ℂ)+3/2+1 = k+5/2 by ring] at q
  exact q

def DottedContent.spin : DottedSpin V WeylPair where
  q := F.rightHook.q (spinUnit 1)
  source := D.source h
  target := D.target h
  proj := D.project h
  casimir := A.op
  first := (A.plus 0).comp (D.source h)
  fundamental := A.linearColumn h
  component k := (A.plus (k+1)).comp (D.source h)
  finite := A.separate h
  small v := A.first_spin (D.source h v)
  large k v := A.high_spin k (D.source h v)

#print axioms XuGap.DottedContent.first_spin
#print axioms XuGap.DottedContent.high_spin

end XuGap
