import UpperSphere
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Arcs between all time-separated directions

Normalize the straight segment in the open upper hemisphere.
The normalized angular measure assigns full measure to the
two charts covered by these arcs and exchange of sites.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500


theorem upper_arc {x y : Momentum} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (px : 0 < x 0) (py : 0 < y 0) :
    ∃ a : SphereArc, a.w 0 = x ∧ a.w 1 = y := by
  let c := fun s : ℝ => (1-s) • x + s • y
  have pos (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : 0 < c s 0 := by
    change 0 < (1-s) * x 0 + s * y 0
    rcases lt_or_eq_of_le hs.2 with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) px)
        (mul_nonneg hs.1 py.le)
    simpa [h] using py
  have nz (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : c s ≠ 0 :=
    fun h => (pos s hs).ne' (by rw [h]; rfl)
  have smooth (s : ℝ) : ContDiffAt ℝ 1 c s := by
    exact (((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)).contDiffAt
  have unit (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖radial (c s)‖ = 1 := by
    rw [radial,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz s hs))]
  have upper (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : 0 < radial (c s) 0 :=
    mul_pos (inv_pos.mpr (norm_pos_iff.mpr (nz s hs))) (pos s hs)
  have reg (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 (fun t => radial (c t)) s :=
    (((smooth s).norm ℝ (nz s hs)).inv (norm_ne_zero_iff.mpr (nz s hs))).smul (smooth s)
  refine ⟨⟨_,unit,upper,reg⟩,?_,?_⟩ <;> simp [c,radial,hx,hy]

theorem ordered_upper (t : ℝ) {w : Momentum} :
    pair_position t (spatial_reflection w) =
      ordered_coordinates t (if w 0 < 0 then -w else w) := by
  rw [pair_position,reflected_axis,if_pos rfl]
  split
  · rw [← map_neg]; rfl
  rfl

theorem arcs_full (t : ℝ) {x : Momentum} (hx : ‖x‖ = 1) (px : 0 < x 0) :
    ∀ᵐ w ∂direction_law, ∃ a : SphereArc, a.w 0 = x ∧
      a.point t 1 = pair_position t (spatial_reflection w) := by
  filter_upwards [direction_support] with w hw
  have hu : ‖if w 0 < 0 then -w else w‖ = 1 := by split <;> simp [hw.1]
  have hp : 0 < (if w 0 < 0 then -w else w) 0 := by
    split
    next h => exact neg_pos.mpr h
    next h => exact lt_of_le_of_ne (le_of_not_gt h) hw.2.symm
  obtain ⟨a,h₀,h₁⟩ := upper_arc hx hu px hp
  exact ⟨a,h₀,by rw [SphereArc.point,h₁,ordered_upper t]⟩

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} (C : MultipletChart Z₀ F) {d e : ℝ}

theorem literal_pair_mean (h : PointScalar F φ) (d t : ℝ) :
    (∫ w, separated_pair C φ (pair_position t (spatial_reflection w)) d ∂direction_law) =
      angular_mean C φ d t :=
  reflected_integral _ (angular_measurable C h d t)

theorem literal_mixed_mean (v w : V) (d t : ℝ) :
    (∫ x, separated_mixed C v w (pair_position t (spatial_reflection x)) d ∂direction_law) =
      ∫ x, angular_mixed C v w d t x ∂direction_law :=
  reflected_integral _ (mixed_measurable C v w d t)

#print axioms XuGap.EnergyUnits.upper_arc
#print axioms XuGap.EnergyUnits.ordered_upper
#print axioms XuGap.EnergyUnits.arcs_full
#print axioms XuGap.EnergyUnits.literal_pair_mean
#print axioms XuGap.EnergyUnits.literal_mixed_mean
end EnergyUnits
end XuGap
