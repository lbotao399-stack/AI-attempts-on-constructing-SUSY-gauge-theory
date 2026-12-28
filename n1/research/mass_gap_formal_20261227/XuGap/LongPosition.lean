import XuGap.LongPlane
import XuGap.TransverseBoost

/-!
# Recover the physical position boost from the momentum action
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

theorem forwardBoost_longPlane (t : ℝ) (k : Momentum) :
    jointVector (forwardBoost (Real.exp t) k) =
      longPlane (Real.cosh t) (-Real.sinh t) (-Real.sinh t) k := by
  ext j
  fin_cases j
  · change ((k 0 + k 3) / Real.exp t + Real.exp t * (k 0-k 3)) / 2 =
      Real.cosh t * k 0 + -Real.sinh t * k 3
    rw [Real.sinh_eq,Real.cosh_eq,Real.exp_neg,div_eq_mul_inv (k 0+k 3)]
    ring
  · rfl
  · rfl
  change ((k 0 + k 3) / Real.exp t - Real.exp t * (k 0-k 3)) / 2 =
    -Real.sinh t * k 0 + Real.cosh t * k 3
  rw [Real.sinh_eq,Real.cosh_eq,Real.exp_neg,div_eq_mul_inv (k 0+k 3)]
  ring

theorem RestAxes.return_position (t : ℝ) (w : Momentum) :
    r.isom (Z.action.position (r.returnBoost t) w) =
      longPlane (Real.cosh t) (Real.sinh t) (Real.sinh t) (r.isom w) := by
  apply ext_inner_left ℝ
  intro y
  obtain ⟨p,rfl⟩ := r.isom.surjective y
  obtain ⟨k,rfl⟩ := (Z.action.onMomenta (r.returnBoost t)).surjective p
  rw [r.isom.inner_map_map,spinPair_all B,r.return_momentum,forwardBoost_longPlane,
    longPlane_dual (by simpa only [sq] using Real.cosh_sq_sub_sinh_sq t :
      (Real.cosh t)^2 - Real.sinh t * Real.sinh t = 1), r.isom.inner_map_map]

#print axioms XuGap.forwardBoost_longPlane
#print axioms XuGap.RestAxes.return_position

end XuGap
