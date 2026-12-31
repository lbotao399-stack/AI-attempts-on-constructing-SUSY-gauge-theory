import ChargeLimit.VolumeRecursion

/-! One common bare lattice in two box descriptions gives pressure
contraction. Only the right endpoint needs a match in the smaller box. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Selection
variable {a b x y d k V : ℝ} {r e : ℝ → ℝ}
variable {B : ℕ → ℕ → Box a b}

structure Matching (B : ℕ → ℕ → Box a b) (m : ℕ) (ρ lo hi : ℝ) : Prop where
  interval : a < b
  step : 0 < m
  nonneg : 0 ≤ ρ
  contract : ρ < 1
  positive : 0 < lo
  rates : ∀ i l, lo ≤ (B i l).slope ∧ (B i l).slope ≤ hi
  first : ∃ C : ℝ, ∀ i, i < m → ∀ l,
    Real.exp (-C * (B i l).size) ≤ (B i l).ratio b
  volumes : ∀ i l, (B i (l+1)).size = ρ * (B (i+m) l).size
  match_at : ∀ i l, ∃ x ∈ Icc a b, (B (i+m) l).ratio b = (B i (l+1)).ratio x

namespace Matching
variable {m : ℕ} {ρ lo hi : ℝ} (h : Matching B m ρ lo hi)
include h

lemma hi_pos : 0 < hi := (B 0 0).slope_pos.trans_le (h.rates 0 0).2

lemma seed : ∃ C, ∀ i, i < m → ∀ l, (B i l).pressure b ≤ C := by
  obtain ⟨C,hc⟩ := h.first
  refine ⟨C,fun i hi l => ?_⟩
  have hm := Real.log_le_log (Real.exp_pos _) (hc i hi l)
  rw [Real.log_exp] at hm
  exact (div_le_iff₀ (B i l).size_pos).mpr (by linarith)

lemma endpoint (i : ℕ) : ∀ l, 0 < (B i l).ratio b := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro l
    by_cases hi : i < m
    · obtain ⟨C,hc⟩ := h.first
      exact (Real.exp_pos _).trans_le (hc i hi l)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    rw [add_comm] at hj
    subst i
    obtain ⟨x,hx,he⟩ := h.match_at j l
    rw [he]
    exact (B j (l+1)).rate.positive (ih j (Nat.lt_add_of_pos_right h.step) _) hx

theorem ratio_pos (i l : ℕ) (hx : x ∈ Icc a b) : 0 < (B i l).ratio x :=
  (B i l).rate.positive (h.endpoint _ _) hx

lemma compare (i l : ℕ) : ∃ x ∈ Icc a b,
    (B (i+m) l).pressure b = ρ * (B i (l+1)).pressure x := by
  obtain ⟨x,hx,he⟩ := h.match_at i l
  refine ⟨x,hx,?_⟩
  rw [Box.pressure,Box.pressure,he,← mul_div_assoc]
  apply (div_eq_div_iff (B (i+m) l).size_pos.ne' (B i (l+1)).size_pos.ne').mpr
  rw [h.volumes]
  ring

lemma shift (i l : ℕ) (hx : x ∈ Icc a b) :
    (B i l).pressure x ≤ (B i l).pressure b + hi * (B i l).negative :=
  ((B i l).shift (h.endpoint i l) hx).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (h.rates i l).2 (B i l).negative_nonneg) _)

theorem recurrence (bound : ∃ K, ∀ i l, (B i l).negative ≤ K) :
    Recursion (fun i l => (B i l).pressure b) (fun i l => hi * (B i l).negative) m ρ := by
  obtain ⟨K,hk⟩ := bound
  refine ⟨h.step,h.nonneg,h.contract,h.seed,⟨hi*K,fun i l =>
    mul_le_mul_of_nonneg_left (hk i l) h.hi_pos.le⟩,fun i l => ?_⟩
  obtain ⟨x,hx,he⟩ := h.compare i l
  rw [he]
  have hu := mul_le_mul_of_nonneg_left (h.shift i (l+1) hx) h.nonneg
  rw [mul_add] at hu
  exact hu.trans (add_le_add_right (mul_le_of_le_one_left
    (mul_nonneg h.hi_pos.le (B i (l+1)).negative_nonneg) h.contract.le) _)

end Matching
end ChargeLimit.Selection
