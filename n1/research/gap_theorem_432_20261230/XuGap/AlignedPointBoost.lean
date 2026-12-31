import XuGap.LocalWeights
import XuGap.PhysicalFrame
import XuGap.PointAxes

/-!
# Identification of the point boost with the physical comparison

Apply the inverse of the chosen boost on the input and cancel it
on the two smooth comparison vectors.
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

variable (P : PointParity R)

variable (h : R.Weights)

def RestAxes.pointBoost : PointBoost (F.rightHook.q (oppositeColumn u)) where
  act := r.localAct R
  parity := P.sign
  invol := P.invol
  odd := P.polar _
  commute := by
    intro t s
    simp only [RestAxes.localAct,PointLorentz.pull,LinearMap.comp_apply,P.rotate]
  shift := r.local_charge R
  spectrum := r.weights h

theorem RestAxes.covariant (R : PointLorentz C B) (e : GapScale) (s : V) :
    R.act (r.boost e).g (r.localAct R (Real.log (1/(e:ℝ))) s) = R.act r.rot s := by
  change R.act (B.longLift e * r.rot) _ = _
  rw [map_mul,Module.End.mul_apply,r.apply_local,PointLorentz.pull,B.forward_log,R.undo]

def RestAxes.pointAxes : PointAxes C (r.frame R) (r.pointBoost P h) where
  rotate := R.act r.rot
  even := fun _ e => P.even e
  rotated := by
    intro s e
    change P.sign s = s at e
    exact P.even (by rw [← P.rotate,e])
  covariance := by
    intro e s
    have b := R.field (r.boost e).g (r.localAct R (Real.log (1/(e:ℝ))) s)
    rw [r.covariant] at b
    exact b

end XuGap
