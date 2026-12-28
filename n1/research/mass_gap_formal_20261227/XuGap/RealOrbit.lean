import XuGap.WickOrbit
import XuGap.WickMatrix

/-!
# Real angles on the same analytic Cartesian path as the physical boost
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

theorem RestAxes.orbit_real (t : ℝ) : r.orbit t = wickMatrix (r.turn t) := by
  funext j k
  apply mul_right_cancel₀ (wickHalf_zero k)
  rw [wickMatrix_column,wickCoord,r.frame_read (r.turn_axes _ _)]
  unfold orbit wickHalf
  by_cases hj : j = 0 <;> by_cases hk : k = 0
  · subst j k
    simp [r.dir_zero,euclidAxis_read]
    ring
  · subst j
    simp [r.dir_zero,euclidAxis_read,hk]
    ring
  · subst k
    simp [r.dir_zero,euclidAxis_read,hj,Ne.symm hj]
    ring_nf
    simp [Complex.I_sq]
    ring
  simp [euclidAxis_read,hj,hk]
  ring

theorem RestAxes.orbit_apply (t : ℝ) (j : Fin 4) (w : Momentum) :
    (∑ k, r.orbit t j k * wickCoord w k) = wickCoord (r.turn t w) j := by
  rw [r.orbit_real, wickMatrix_apply]

#print axioms XuGap.RestAxes.orbit_real
#print axioms XuGap.RestAxes.orbit_apply

end XuGap
