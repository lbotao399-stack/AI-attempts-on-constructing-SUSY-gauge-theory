import XuGap.WardImbalanceKernel

/-!
# All nonzero sampled frequencies stay off the quadratic period
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardImbalance

def damping (s : ℝ) := 1 - Real.cos (2*s)

theorem damping_pos {t : ℝ} (h : 0 < t) (hπ : 2*t ≤ Real.pi) :
    0 < damping t := by
  unfold damping
  have hs := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ (by positivity)
  rw [Real.cos_zero] at hs
  exact sub_pos.mpr hs

theorem tone_range {i j n : ℕ} (hi : i ∈ Finset.range n) (hj : j ∈ Finset.range n)
    (hne : i ≠ j) {t : ℝ} (ht : 0 < t) :
    t ≤ |tone t i j| ∧ |tone t i j| ≤ (n:ℝ) * t := by
  have hl : 1 ≤ |(i:ℤ)-j| := by
    simp only [Finset.mem_range] at hi hj
    rw [abs_eq_max_neg]
    omega
  have hr : |(i:ℤ)-j| ≤ (n:ℤ) := by
    simp only [Finset.mem_range] at hi hj
    rw [abs_eq_max_neg]
    omega
  have hl' : 1 ≤ |(i:ℝ)-j| := by exact_mod_cast hl
  have hr' : |(i:ℝ)-j| ≤ (n:ℝ) := by exact_mod_cast hr
  rw [tone,abs_mul,abs_of_pos ht]
  exact ⟨by simpa using mul_le_mul_of_nonneg_right hl' ht.le,
    mul_le_mul_of_nonneg_right hr' ht.le⟩

theorem tone_damping {i j n : ℕ} (hi : i ∈ Finset.range n) (hj : j ∈ Finset.range n)
    (hne : i ≠ j) {t : ℝ} (ht : 0 < t) (hπ : 2*(n:ℝ)*t ≤ Real.pi) :
    damping t ≤ damping (tone t i j) := by
  obtain ⟨hl,hr⟩ := tone_range hi hj hne ht
  have hf : 2*|tone t i j| ≤ Real.pi := by linarith only [hr,hπ]
  unfold damping
  rw [← Real.cos_abs (2*tone t i j),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact sub_le_sub_left (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    hf (by linarith only [hl])) _

#print axioms XuGap.WardImbalance.damping
#print axioms XuGap.WardImbalance.damping_pos
#print axioms XuGap.WardImbalance.tone_range
#print axioms XuGap.WardImbalance.tone_damping

end XuGap.WardImbalance
