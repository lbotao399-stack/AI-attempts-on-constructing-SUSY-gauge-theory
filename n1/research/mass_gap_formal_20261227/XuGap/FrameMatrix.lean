import XuGap.TransverseBoost
import XuGap.LongTurn

/-!
# Cartesian entries after conjugation by any aligned spatial frame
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

def RestAxes.turn (t : ℝ) : Momentum ≃ₗᵢ[ℝ] Momentum :=
  (r.isom.trans (longTurn t)).trans r.isom.symm

theorem RestAxes.turn_axes (t : ℝ) (w : Momentum) :
    r.isom (r.turn t w) =
      longPlane (Real.cos t) (Real.sin t) (-Real.sin t) (r.isom w) := by
  simp only [turn,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply,
    longTurn_read]

theorem euclidAxis_inner (j : Fin 4) (w : Momentum) : ⟪euclidAxis j,w⟫_ℝ = w j := by
  simp [euclidAxis,EuclideanSpace.inner_single_left]

theorem RestAxes.turn_time : r.isom (euclidAxis 0) = euclidAxis 0 := by
  apply ext_inner_right ℝ
  intro y
  obtain ⟨w,rfl⟩ := r.isom.surjective y
  rw [r.isom.inner_map_map,euclidAxis_inner,euclidAxis_inner,r.isom_time]

def RestAxes.dir (j : Fin 4) := r.isom (euclidAxis j) 3

theorem RestAxes.dir_zero : r.dir 0 = 0 := by
  rw [dir,r.turn_time,euclidAxis_read]
  simp only [if_neg (by decide : (0 : Fin 4) ≠ 3)]

theorem RestAxes.frame_read {a b c : ℝ} {j k : Fin 4}
    (hw : r.isom w = longPlane a b c (r.isom (euclidAxis k))) :
    w j = euclidAxis k j + ((a-1)*euclidAxis k 0 + b*r.dir k)*euclidAxis j 0 +
      (c*euclidAxis k 0 + (a-1)*r.dir k)*r.dir j := by
  rw [← euclidAxis_inner j w,← r.isom.inner_map_map,hw,longPlane_inner,r.isom.inner_map_map,
    euclidAxis_inner,r.isom_time,r.isom_time]
  rfl

#print axioms XuGap.RestAxes.turn_axes
#print axioms XuGap.euclidAxis_inner
#print axioms XuGap.RestAxes.turn_time
#print axioms XuGap.RestAxes.dir_zero
#print axioms XuGap.RestAxes.frame_read

end XuGap
