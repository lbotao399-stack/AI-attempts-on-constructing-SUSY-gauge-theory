import SelectedSector.EmptyWard
import XuGap.NativeOriginalSeparatedTests947
import XuGap.IdentitySmear

/-! Evaluate the one-site field using the original identity at an
arbitrary separated second site. The identity permits that site
to depend on the actual finite support of a spectator variation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R}
attribute [local instance] sphere_compact
variable {I : Type} {p : Separated I V} {L : SiteData I V}

open NativeOriginalFreeSpectator947
variable {u : V} (a : ScalarIdentity F u)
    (pos : L.positionLaw (fun j => F.vectorEnd (euclidAxis j)))

theorem side_valid {x : Momentum} {r : ℝ} (hx : x ≠ 0) (hr : ‖x‖ < r) :
    separatedAt r (0,x) := by
  refine ⟨?_,Ne.symm hx⟩
  simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using hr

def side (r : ℝ) : Momentum := (r/2) • euclidAxis 0

theorem side_norm {r : ℝ} (h : 0 < r) : ‖side r‖ = r/2 := by
  simp [side,norm_smul,euclidAxis,EuclideanSpace.norm_single,Real.norm_of_nonneg (half_pos h).le]

theorem side_ne {r : ℝ} (h : 0 < r) : side r ≠ 0 :=
  norm_pos_iff.mp ((half_pos h).trans_eq (side_norm h).symm)

omit [MeasurableSpace Λ] in
theorem unit_vector (a : ScalarIdentity F u) (x : Momentum) : F.vectorEnd x u = 0 := by
  simp only [PointMultiplet.vectorEnd_apply,PointMultiplet.vector,a.stationary,pauliRead_zero,
    smul_zero,Finset.sum_const_zero]

include pos a in
omit [MeasurableSpace Λ] in
theorem unit_position (v : V) (i : I) {x : Momentum} (hx : x ≠ 0) (hr : ‖x‖ < L.radius i) :
    HasFDerivAt (fun y => L.obs i (0,y) v u) (0 : Momentum →L[ℝ] ℂ) x := by
  let d := ContinuousLinearMap.inr ℝ Momentum Momentum
  have e := side_valid hx hr
  have h := (L.smooth i (0,x) e v u).hasFDerivAt.comp x d.hasFDerivAt
  have z : (fderiv ℝ (fun y => L.obs i y v u) (0,x)).comp d = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    have m (j : Fin 4) : fderiv ℝ (fun y => L.obs i y v u) (0,x) (d (euclidAxis j)) = 0 := by
      exact (pos i (0,x) e v u j).2.trans (by rw [unit_vector a,map_zero,mul_zero])
    rw [←euclid_sum_axes w]
    simp only [map_sum,map_smul,ContinuousLinearMap.comp_apply,m,smul_zero,
      Finset.sum_const_zero,ContinuousLinearMap.zero_apply]
  rw [z] at h
  exact h

def atUnit (L : SiteData I V) (u : V) (i : I) : V →ₗ[ℂ] ℂ :=
  (L.obs i (0,side (L.radius i))).flip u

include pos a in
omit [MeasurableSpace Λ] in
theorem atUnit_read (i : I) (v : V) {x : Momentum} (hx : x ≠ 0) (hr : ‖x‖ < L.radius i) :
    atUnit L u i v = L.obs i (0,x) v u :=
  punctured (L.pos i) (fun y => L.obs i (0,y) v u)
    (fun _ hn h => unit_position a pos v i hn h) (side_ne (L.pos i))
      ((side_norm (L.pos i)).trans_lt (half_lt_self (L.pos i))) hx hr

#print axioms XuGap.SelectedSector.side_valid
#print axioms XuGap.SelectedSector.side
#print axioms XuGap.SelectedSector.side_norm
#print axioms XuGap.SelectedSector.side_ne
#print axioms XuGap.SelectedSector.unit_vector
#print axioms XuGap.SelectedSector.unit_position
#print axioms XuGap.SelectedSector.atUnit
#print axioms XuGap.SelectedSector.atUnit_read
end XuGap.SelectedSector
