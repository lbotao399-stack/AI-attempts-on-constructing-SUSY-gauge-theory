import XuGap.OrientedBoost

/-!
# Returning to the reference columns

The inverse rotation is determined by the transverse axes. Both
dotted charges transform by this same change of basis.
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

theorem PointLorentz.cancel (R : PointLorentz C B) (g : Λ) (s : V) :
    R.act g⁻¹ (R.act g s) = s := by
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]

theorem PointLorentz.undo (R : PointLorentz C B) (g : Λ) (s : V) :
    R.act g (R.act g⁻¹ s) = s := by
  rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]

theorem PointLorentz.injective (R : PointLorentz C B) (g : Λ) :
    Function.Injective (R.act g) := (Function.LeftInverse.injective (R.cancel g))

theorem RestAxes.reverse (i : Fin 2) : B.matrix r.rot⁻¹ (spinUnit i) = spinAxes u i := by
  rw [← r.align i,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]

theorem RestAxes.first : B.matrix r.rot u = spinUnit 0 := r.align 0

theorem RestAxes.dotted : dottedMap (B.matrix r.rot) (conj u) = spinUnit 0 := by
  rw [dottedMap_conj,r.first]
  ext i
  simp [spinUnit,Pi.single_apply]

theorem RestAxes.second :
    dottedMap (B.matrix r.rot) (oppositeColumn u) = spinUnit 1 := by
  have t : B.matrix r.rot (conj (oppositeColumn u)) = spinUnit 1 := r.align 1
  change conj (B.matrix r.rot (conj (oppositeColumn u))) = _
  rw [t]
  ext i
  simp [spinUnit,Pi.single_apply]

variable (R)

theorem RestAxes.charge (s : V) :
    R.act r.rot (F.rightHook.q (oppositeColumn u) s) =
      F.rightHook.q (spinUnit 1) (R.act r.rot s) := by rw [R.right,r.second]

theorem RestAxes.derivative (s : V) :
    R.act r.rot (F.nullD u s) = F.nullD (spinUnit 0) (R.act r.rot s) := by
  rw [F.null_translation,R.translate,r.first,r.dotted,F.null_translation]
  have e : conj (spinUnit 0) = spinUnit 0 := by ext i; simp [spinUnit,Pi.single_apply]
  rw [e]

#print axioms XuGap.PointLorentz.cancel
#print axioms XuGap.PointLorentz.undo
#print axioms XuGap.PointLorentz.injective
#print axioms XuGap.RestAxes.reverse
#print axioms XuGap.RestAxes.first
#print axioms XuGap.RestAxes.dotted
#print axioms XuGap.RestAxes.second
#print axioms XuGap.RestAxes.charge
#print axioms XuGap.RestAxes.derivative

end XuGap
