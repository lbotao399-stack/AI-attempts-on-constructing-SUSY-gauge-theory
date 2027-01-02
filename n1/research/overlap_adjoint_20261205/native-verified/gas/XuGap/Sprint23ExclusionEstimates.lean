import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A two-radius bound for exact finite exclusions in a commutative normed
ring. The slack between radii pays for one distinguished change in a product. -/
noncomputable section
namespace XuGap.Sprint23
open Ring
variable {R : Type*} [NormedCommRing R]
variable {u e : ℝ} {n : ℕ} {z w v t : R}

def stable (u e : ℝ) (n : ℕ) (z w : R) : Prop :=
  ‖z‖ ≤ (1 + u)^n ∧ ‖w‖ ≤ (1 + u)^n ∧
    ‖z - w‖ ≤ e * ((1 + 2*u)^n - (1 + u)^n)

theorem stable_one [NormOneClass R] : stable u e n (1 : R) 1 ↔
    1 ≤ (1 + u)^n ∧ 0 ≤ e * ((1 + 2*u)^n - (1 + u)^n) := by
  simp [stable]

theorem stable_mul (hu : 0 ≤ u) (he : 0 ≤ e)
    (h : stable u e 1 z w) (k : stable u e n v t) :
    stable u e (n+1) (z*v) (w*t) := by
  obtain ⟨hz, hw, hd⟩ := h
  obtain ⟨hv, ht, hk⟩ := k
  rw [pow_one] at hz hw
  rw [pow_one, pow_one, show 1+2*u-(1+u) = u by ring] at hd
  have hp : (1+u)^n ≤ (1+2*u)^n :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  unfold stable
  rw [pow_succ', pow_succ']
  refine ⟨(norm_mul_le _ _).trans (mul_le_mul hz hv (norm_nonneg _) (by positivity)),
    (norm_mul_le _ _).trans (mul_le_mul hw ht (norm_nonneg _) (by positivity)), ?_⟩
  calc
    ‖z*v-w*t‖ = ‖(z-w)*v + w*(v-t)‖ := by ring_nf
    _ ≤ ‖z-w‖*‖v‖ + ‖w‖*‖v-t‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ e*u*(1+2*u)^n + (1+u)*(e*((1+2*u)^n-(1+u)^n)) :=
      add_le_add (mul_le_mul hd (hv.trans hp) (norm_nonneg _) (by positivity))
        (mul_le_mul hw hk (norm_nonneg _) (by positivity))
    _ = _ := by ring

variable [NormOneClass R] [HasSummableGeomSeries R]

theorem small_inverse (hu : 0 ≤ u) (hu' : u ≤ 1) (hz : ‖z‖ ≤ u/8) :
    IsUnit (1+z) ∧ ‖inverse (1+z)‖ ≤ 1+u := by
  have hi : IsUnit (1+z) := by
    rw [← sub_neg_eq_add]
    exact isUnit_one_sub_of_norm_lt_one (by rw [norm_neg]; linarith)
  refine ⟨hi, ?_⟩
  let q := inverse (1+z)
  have hq : q = 1 - z*q := by
    have h : (1+z)*q = 1 := mul_inverse_cancel _ hi
    rw [add_mul, one_mul] at h
    exact eq_sub_of_add_eq h
  have h : ‖q‖ ≤ 1 + u/8*‖q‖ := calc
    ‖q‖ = ‖1-z*q‖ := congrArg norm hq
    _ ≤ ‖(1:R)‖ + ‖z*q‖ := norm_sub_le _ _
    _ ≤ 1 + u/8*‖q‖ := by
      rw [norm_one]
      exact add_le_add le_rfl ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))
  change ‖q‖ ≤ 1+u
  have b : ‖q‖ ≤ 2 := by nlinarith [norm_nonneg q]
  nlinarith

theorem stable_inverse (hu : 0 ≤ u) (hu' : u ≤ 1) (he : 0 ≤ e)
    (hz : ‖z‖ ≤ u/8) (hw : ‖w‖ ≤ u/8) (hd : ‖z-w‖ ≤ e*u/4) :
    IsUnit (1+z) ∧ IsUnit (1+w) ∧ stable u e 1 (inverse (1+z)) (inverse (1+w)) := by
  obtain ⟨iz,bz⟩ := small_inverse hu hu' hz
  obtain ⟨iw,bw⟩ := small_inverse hu hu' hw
  refine ⟨iz,iw, ?_⟩
  unfold stable
  rw [pow_one, pow_one, show 1+2*u-(1+u) = u by ring]
  refine ⟨bz,bw, ?_⟩
  have eq : inverse (1+z) - inverse (1+w) =
      inverse (1+z) * (w-z) * inverse (1+w) := by
    calc
      _ = inverse (1+z) * ((1+w)*inverse (1+w)) -
          (inverse (1+z)*(1+z)) * inverse (1+w) := by
        rw [mul_inverse_cancel _ iw, inverse_mul_cancel _ iz, one_mul, mul_one]
      _ = _ := by ring
  rw [eq]
  calc
    _ ≤ ‖inverse (1+z)*(w-z)‖ * ‖inverse (1+w)‖ := norm_mul_le _ _
    _ ≤ (2*(e*u/4))*2 := by
      rw [norm_sub_rev] at hd
      exact mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (bz.trans (by linarith)) hd (norm_nonneg _) (by norm_num)))
          (bw.trans (by linarith)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end XuGap.Sprint23
#print axioms XuGap.Sprint23.stable
#print axioms XuGap.Sprint23.stable_one
#print axioms XuGap.Sprint23.stable_mul
#print axioms XuGap.Sprint23.small_inverse
#print axioms XuGap.Sprint23.stable_inverse
