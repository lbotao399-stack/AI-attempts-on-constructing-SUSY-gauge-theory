import ChargeLimit.GibbsDyadic

/-! A Gaussian-to-cap comparison constant chosen before volume and temperature. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

def size (R : ℝ) := (2*R+1)^Laplace.dim Unit

lemma size_one (hR : 0 < R) : 1 ≤ size R :=
  one_le_pow₀ (by linarith)

lemma size_pos (hR : 0 < R) : 0 < size R := one_pos.trans_le (size_one hR)

lemma step (hk : 0 < κ) (hR : 0 < R) (ha : 2*discount ≤ κ*R^2)
    (hb : 0 < β) (hr : 0 < r) (hs : β*r^2 = 1)
    (ih : gaussian (κ*(β/4)) ≤ 2 * size R * mass (2*r)) :
    gaussian (κ*β) ≤ 2 * size R * mass r := by
  have h1 : mass (R*r) ≤ size R * mass r := doubling hr hR
  have h2 := doubling hr (show (0:ℝ) < 2 by norm_num)
  norm_num at h2
  have hf := size_pos hR
  have hv := mass_pos hr
  have h3 := ih.trans (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * size R by positivity))
  apply (split hk hR ha hb hr hs).trans
  apply (add_le_add h1 (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)).trans
  have h := mul_le_mul_of_nonneg_right discount_exp (mul_nonneg hf.le hv.le)
  linarith only [h]

lemma dyadic (hk : 0 < κ) (hR : 0 < R) (ha : 2*discount ≤ κ*R^2)
    (hb : 0 < β) (hr : 0 < r) (hs : β*r^2 = 1) :
    gaussian (κ*β) ≤ 2 * size R * mass r := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (3/r) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ hr] at hn
  induction n generalizing β r with
  | zero =>
    rw [pow_zero,one_mul] at hn
    have h := Laplace.vol_mono Unit hn.le
    rw [Laplace.full,volume hr] at h
    exact (one_le (mul_pos hk hb).le).trans (one_le_mul_of_one_le_of_one_le
      (by linarith [size_one hR]) h)
  | succ n ih =>
    rw [pow_succ,mul_assoc] at hn
    exact step hk hR ha hb hr hs (ih (by positivity) (by positivity) (by linarith) hn)

theorem upper (hk : 0 < κ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ β r : ℝ, 0 < β → 0 < r → β*r^2 = 1 →
    gaussian (κ*β) ≤ C * mass r := by
  have hd := discount_pos
  let R := Real.sqrt (2*discount/κ)
  have hR : 0 < R := by unfold R; positivity
  have he : 2*discount ≤ κ*R^2 := by
    rw [show R^2 = 2*discount/κ from Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)
  exact ⟨2 * size R,by linarith [size_one hR],fun _ _ => dyadic hk hR he⟩

end ChargeLimit.Gibbs
