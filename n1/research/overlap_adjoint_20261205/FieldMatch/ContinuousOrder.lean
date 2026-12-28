import OrderedLinearity
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Passing from the four directional calculations to the full differential

The mean-value estimate is local on a positive-time ball. It uses
operator-norm continuity and makes no assertion at coincident times.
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


open Metric Asymptotics

theorem continuous_lines {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : E → Y) (D : E → E →L[ℝ] Y) {x : E} (c : ContinuousAt D x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v : E, HasDerivAt (fun t : ℝ => f (y+t • v)) (D y v) 0) :
    HasFDerivAt f (D x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε hε
  have hc : ∀ᶠ y in 𝓝 x, ‖D y - D x‖ < ε := by
    simpa only [dist_eq_norm] using (c.tendsto.eventually (Metric.ball_mem_nhds (D x) hε) :
      ∀ᶠ y in 𝓝 x, dist (D y) (D x) < ε)
  obtain ⟨δ,hδ,s⟩ := Metric.mem_nhds_iff.mp (h.and hc)
  filter_upwards [Metric.ball_mem_nhds (0:E) hδ] with v hv
  rw [mem_ball,dist_zero_right] at hv
  have small (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x + t • v ∈ ball x δ := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
  have step (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun r : ℝ => f (x + r • v)) (D (x + t • v) v) t := by
    have a := (s (small t ht)).1 v
    have b := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact a :
      HasDerivAt (fun r : ℝ => f (x + t • v + r • v)) (D (x + t • v) v) (t-t))
    refine b.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    change f _ = f (x+t • v+(r-t) • v)
    rw [add_assoc,← add_smul,show t+(r-t) = r by ring]
  have m : ‖(f (x + (1:ℝ) • v) - (1:ℝ) • D x v) -
      (f (x + (0:ℝ) • v) - (0:ℝ) • D x v)‖ ≤ ε * ‖v‖ := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun r : ℝ => f (x + r • v) - r • D x v)
      (f' := fun t => D (x + t • v) v - D x v)
    · intro t ht
      exact ((step t ht).sub (by simpa using (hasDerivAt_id' t).smul_const (D x v) :
        HasDerivAt (fun r : ℝ => r • D x v) (D x v) t)).hasDerivWithinAt
    intro t ht
    exact ((D (x+t • v) - D x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (le_of_lt (s (small t (Ico_subset_Icc_self ht))).2) (norm_nonneg _))
  simpa only [one_smul,zero_smul,add_zero,sub_zero,sub_right_comm (f (x+v))] using m

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} (C : MultipletChart Z₀ F) {d e : ℝ}

theorem continuous_cross (v w : V) (d e : ℝ) :
    Continuous fun x => ordered_cross C v w x d e := by
  simp_rw [cross_ends]
  exact ((continuous_end J d).mul (cross_continuous C v w d e)).mul (continuous_end J d)

theorem continuous_sep (v w : V) (d : ℝ) {x : FourMomentum} (hx : 0 < x.1) :
    ContinuousAt (fun x => sep_order C x d v w) x := by
  have h : ∀ᶠ y : FourMomentum in 𝓝 x, x.1/2 < y.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds (half_lt_self hx))
  obtain ⟨δ,hδ,s⟩ := Metric.mem_nhds_iff.mp h
  let K := closedBall x (δ/2)
  have hxK : x ∈ K := mem_closedBall_self (half_pos hδ).le
  letI : Nonempty K := ⟨⟨x,hxK⟩⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have u := cross_uniform C v w d (fun y : K => y.val) continuous_subtype_val
    (half_pos hx) (fun y => (le_of_lt (s (closedBall_subset_ball (half_lt_self hδ)
      y.property))).trans (le_abs_self _))
  have hc : ContinuousOn (fun x => sep_order C x d v w) K := by
    rw [continuousOn_iff_continuous_restrict]
    exact u.continuous (Eventually.of_forall fun e =>
      (continuous_cross C v w d e).comp continuous_subtype_val)
  exact hc.continuousAt (closedBall_mem_nhds x (half_pos hδ))

#print axioms XuGap.EnergyUnits.continuous_lines
#print axioms XuGap.EnergyUnits.continuous_cross
#print axioms XuGap.EnergyUnits.continuous_sep
end EnergyUnits
end XuGap
