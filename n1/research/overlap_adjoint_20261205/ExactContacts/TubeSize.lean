import ExactContacts.TubeVolume
import ExactContacts.HaarPacking

/-!
# Lower and upper Haar bounds on all gauge translates together
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {r : ℝ} (p : 0 < r)

open scoped Matrix.L2OpNorm

include p in
theorem link_lower (t : r ≤ 1) : r^3/46656 ≤ linkFraction r := by
  let k := ⌈r⁻¹⌉₊
  have u : r⁻¹ ≤ (k:ℝ) := Nat.le_ceil _
  have k₀ : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) u
  have v : (k:ℝ) < r⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  have e : (k:ℝ)⁻¹ ≤ r := (inv_le_comm₀ k₀ p).mpr u
  have w : r/2 ≤ (k:ℝ)⁻¹ := by
    rw [← one_div,le_div_iff₀ k₀]
    have m := mul_lt_mul_of_pos_left v p
    rw [mul_add,mul_inv_cancel₀ p.ne',mul_one] at m
    linarith only [m,t]
  refine le_trans ?_ ((single_ball k (by exact_mod_cast k₀) 1).trans
    (measureReal_mono (μ:=gaugeHaar) (show linkBall 1 (k:ℝ)⁻¹ ⊆ linkBall 1 r from
      fun _ h => lt_of_lt_of_le h e)))
  rw [show r^3/46656 = (1/5832)*(r/2)^3 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) w _) (by norm_num)

variable (U : Config n)
include p

theorem tube_lower :
    linkFraction r ^ (3*n^4+1) ≤ (linkMeasure n).real (tube U r) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have m := (tube_open U r).measurableSet
  rw [← integral_indicator_one m]
  refine (mul_one _).ge.trans (tree_floor U _ ((integrable_const _).indicator m)
    (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) ?_ p ?_)
  · intro g A
    classical
    simp only [Set.indicator_apply,tube_invariant]
  exact fun A h => (Set.indicator_of_mem (patch_tube U r h) (1 : Config n → ℝ)).ge

theorem tube_upper (t : r ≤ 1) :
    (linkMeasure n).real (tube U r) ≤ (46656*24^12*r^9)^(n^4) := by
  apply le_of_mul_le_mul_right _ (pow_pos (link_positive p) (n^4))
  refine (tube_volume U r).trans ?_
  rw [pow_mul,←mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (pow_le_pow_left₀ (link_nonneg _) (link_upper (show 0 < 3*r by positivity)) 4).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (link_lower p t)
    (by positivity : 0 ≤ 46656*24^12*r^9))
  exact le_of_eq (by ring)

end ExactContacts.Marked
