import XuGap.AlignedPointBoost

/-!
# One left Cartan Ward identity, transported to every orientation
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
variable (W : PointRotation (F.rightHook.q (spinUnit 1)))

def ReferenceCartan (W : PointRotation (F.rightHook.q (spinUnit 1))) :=
  ∀ v, W.act (F.nullD (spinUnit 0) v) =
    (1/2:ℂ) • F.nullD (spinUnit 0) v + F.nullD (spinUnit 0) (W.act v)

variable (R)

def RestAxes.cartan : PointRotation (F.rightHook.q (oppositeColumn u)) where
  act := (R.act r.rot⁻¹).comp (W.act.comp (R.act r.rot))
  ward := by
    intro s hs
    have e := r.charge R s
    rw [hs,map_zero] at e
    obtain ⟨x,hx⟩ := W.ward _ e.symm
    refine ⟨R.act r.rot⁻¹ x,?_⟩
    apply R.injective r.rot
    rw [r.charge,R.undo,hx,LinearMap.comp_apply,LinearMap.comp_apply,R.undo]

theorem RestAxes.act_cartan (s : V) :
    R.act r.rot ((r.cartan R W).act s) = W.act (R.act r.rot s) := R.undo _ _

theorem RestAxes.cartan_derivative (h : ReferenceCartan W) (s : V) :
    (r.cartan R W).act (F.nullD u s) =
      (1/2:ℂ) • F.nullD u s + F.nullD u ((r.cartan R W).act s) := by
  apply R.injective r.rot
  rw [r.act_cartan,r.derivative,h,map_add,map_smul,r.derivative,r.derivative,r.act_cartan]

#print axioms XuGap.RestAxes.act_cartan
#print axioms XuGap.RestAxes.cartan_derivative

end XuGap
