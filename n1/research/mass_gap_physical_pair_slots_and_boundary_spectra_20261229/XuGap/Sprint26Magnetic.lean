import XuGap.Sprint26ChargedRead
import XuGap.Sprint26FourZero

/-!
# Same-configuration specialization for the magnetic trial chain

Use the transfer estimates on d.F in BandCount.band_estimates before the
final call to shifted_lower. The new spectral price uses the dimensionless
input t from that proof.
-/
noncomputable section
namespace XuGap.Sprint26
open scoped InnerProductSpace
open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {A B P F : Submodule ℂ E} {n t ε : ℝ}

/-- With exactly the source absorption inequality, the opposite price can
be raised to ε/(64 n). We only use the estimates already on the final F. -/
theorem shifted64 (hn : 1 ≤ n) (ht : 0 ≤ t) (he : 0 < ε) (he1 : ε ≤ 1/4)
    (small : 12*(ε+32*t)*t ≤ ε) (plus : A ≤ P) (minus : B ≤ Pᗮ)
    (high : ∀ w ∈ Bᗮ ⊓ Pᗮ, ‖w‖ ≤ 6*n*‖pr Fᗮ w‖)
    (lowB : ∀ b ∈ B, n * ‖pr Fᗮ b‖ ≤ t * ‖b‖)
    (lowA : ∀ p ∈ A, n * ‖pr F p‖ ≤ t * ‖p‖)
    (signal : ∀ b ∈ B, ∀ r : ℝ, (∀ p ∈ A, n * ‖⟪p, overlap P F b⟫_ℂ‖ ≤ r * ‖p‖) →
      ε * ‖b‖ ≤ 32*r) :
    ∀ w ∈ Pᗮ, ε/(64*n) * ‖w‖ ≤ ‖pr Fᗮ w‖ := by
  have np : 0 < n := by linarith
  have cp : 0 < 1/(6*n) := by positivity
  have cap : 1/(6*n) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h : ∀ w ∈ Bᗮ ⊓ Pᗮ, 1/(6*n) * ‖w‖ ≤ ‖pr Fᗮ w‖ := by
    intro w hw
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact high w hw
  have a : ∀ b ∈ B, ‖pr Fᗮ b‖ ≤ t/n * ‖b‖ := by
    intro b hb
    rw [div_mul_eq_mul_div, le_div_iff₀ np, mul_comm]
    exact lowB b hb
  have lt : ε/(64*n) < 1/(6*n) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right he1 np.le, np]
  have read := charged_floor hn ht small plus minus high lowB lowA signal
  refine response_opposite_gap minus cp cap h a read (by positivity) lt (by positivity) ?_
  have e : (1/(6*n))^2 + (t/n)^2 ≤ (1/(6*n))^2 * (1+12*t)^2 := by
    have u : t/n = (1/(6*n)) * (6*t) := by
      rw [div_mul_eq_mul_div, div_eq_div_iff np.ne' (by positivity)]
      ring
    have v : 1 + (6*t)^2 ≤ (1+12*t)^2 := by nlinarith [sq_nonneg t]
    rw [u, mul_pow (1/(6*n)) (6*t)]
    simpa only [mul_add, mul_one] using
      mul_le_mul_of_nonneg_left v (sq_nonneg (1/(6*n)))
  have k := (sub_le_self _ (sq_nonneg (ε/(64*n)))).trans e
  exact (mul_le_mul_of_nonneg_left k (sq_nonneg (ε/(64*n)))).trans_eq (by ring)

/-- The six plus trials lose two coordinates. On their surviving complement
one retains a quantitative lower Gram, independent of the small shift ε. -/
theorem trial_plus_gram (plus : A ≤ P)
    (six : finrank ℂ A = 6) (four : finrank ℂ ↥(Fᗮ ⊓ P) = 4)
    (high : ∀ w ∈ Aᗮ ⊓ P, ‖w‖ ≤ 6*n*‖pr F w‖)
    (low : ∀ p ∈ A, n * ‖pr F p‖ ≤ t * ‖p‖) :
    let K := Fᗮ ⊓ P
    finrank ℂ (lost A K) = 2 ∧
    (∀ x ∈ (lost A K)ᗮ ⊓ A, ‖x‖^2 ≤ (1 + (6*t)^2) * ‖pr K x‖^2) := by
  let m := 1 / Real.sqrt (1 + (6*t)^2)
  have mp : 0 < m := (graph_cosine (6*t)).1
  have e : m^2 = 1 / (1 + (6*t)^2) := by
    unfold m
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have h : ∀ x ∈ Fᗮ ⊓ P, m * ‖x‖ ≤ ‖pr A x‖ := by
    rintro x ⟨hf, hp⟩
    have q := high (pr Aᗮ x) ⟨pr_mem _ _, pr_rest plus hp⟩
    have f : pr F (pr Aᗮ x) = -pr F (pr A x) := by
      rw [pr_other, map_sub, pr_zero.mpr hf, zero_sub]
    rw [f, norm_neg] at q
    have a : ‖pr Aᗮ x‖ ≤ 6*t*‖pr A x‖ := by
      linarith only [q, low _ (pr_mem A x)]
    apply (sq_le_sq₀ (mul_nonneg mp.le (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow, e, one_div, inv_mul_le_iff₀ (by positivity), pr_sq A x]
    have b := pow_le_pow_left₀ (norm_nonneg _) a 2
    rw [mul_pow] at b
    linarith only [b]
  obtain ⟨r, k, _⟩ := reverse_with_loss mp h
  refine ⟨by unfold lost; omega, fun x hx => ?_⟩
  have u := (floor_gram mp.le (k x hx)).1
  rwa [e, one_div, inv_mul_le_iff₀ (by positivity)] at u

/-- The source index, direct trials, high tests and charged response, all
at the same F, now yield the full reduced floor and surviving trial Gram. -/
theorem magnetic_chain (hn : 1 ≤ n) (ht : 0 ≤ t) (he : 0 < ε) (he1 : ε ≤ 1/4)
    (small : 12*(ε+32*t)*t ≤ ε) (plus : A ≤ P) (minus : B ≤ Pᗮ)
    (six : finrank ℂ A = 6) (index : finrank ℂ F + 4 = finrank ℂ P)
    (highA : ∀ w ∈ Aᗮ ⊓ P, ‖w‖ ≤ 6*n*‖pr F w‖)
    (highB : ∀ w ∈ Bᗮ ⊓ Pᗮ, ‖w‖ ≤ 6*n*‖pr Fᗮ w‖)
    (lowB : ∀ b ∈ B, n * ‖pr Fᗮ b‖ ≤ t * ‖b‖)
    (lowA : ∀ p ∈ A, n * ‖pr F p‖ ≤ t * ‖p‖)
    (signal : ∀ b ∈ B, ∀ r : ℝ, (∀ p ∈ A, n * ‖⟪p, overlap P F b⟫_ℂ‖ ≤ r * ‖p‖) →
      ε * ‖b‖ ≤ 32*r) :
    let K := Fᗮ ⊓ P
    F ⊓ Pᗮ = ⊥ ∧ LinearMap.ker (overlap P F) = K ∧ finrank ℂ K = 4 ∧
    (∀ x ∈ Kᗮ, ε/(64*n) * ‖x‖ ≤ ‖overlap P F x‖) ∧
    finrank ℂ (lost A K) = 2 ∧
    (∀ x ∈ (lost A K)ᗮ ⊓ A, ‖x‖^2 ≤ (1 + (6*t)^2) * ‖pr K x‖^2) := by
  have np : 0 < n := by linarith
  have cp : 0 < ε/(64*n) := by positivity
  have cap : ε/(64*n) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hm := shifted64 hn ht he he1 small plus minus highB lowB lowA signal
  obtain ⟨k, m⟩ := four_zero_count cp hm index
  rw [k] at m
  exact ⟨full_minus cp hm, k, m, (overlap_full_gap cp cap hm).2,
    trial_plus_gram plus six m highA lowA⟩

end XuGap.Sprint26
end

#print axioms XuGap.Sprint26.shifted64
#print axioms XuGap.Sprint26.trial_plus_gram
#print axioms XuGap.Sprint26.magnetic_chain
