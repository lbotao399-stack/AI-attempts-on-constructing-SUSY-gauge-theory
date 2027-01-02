import ExactContacts.BoostBound
import ExactContacts.LinearCost

/-!
# Linear depth achieves any fixed exponential absolute precision for a determinant probe
-/

noncomputable section
namespace ExactContacts.Sampling

open scoped Matrix Matrix.L2OpNorm
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap ExactContacts.Marked
variable {n : ℕ} [NeZero n] {k d : ℕ} {β z r : ℝ} {A B : Op n} {U : Config n}
variable {v l : ℕ} {q : ℝ}

theorem linear_precision (p : 0 < q) (u : 1 ≤ r) :
    ∃ k : ℕ, 0 < k ∧ ∀ v l d : ℕ, 0 < v → k*(v+l) ≤ d →
      r^v*(1023/1024:ℝ)^d ≤ q^(v+l) := by
  have h := zero_lt_one.trans_le u
  obtain ⟨j,a⟩ := exists_pow_lt_of_lt_one (show 0 < q/r by positivity)
    (by norm_num : (1023/1024:ℝ) < 1)
  refine ⟨j+1,by omega,fun v l d _ e => ?_⟩
  have y : r*(1023/1024:ℝ)^(j+1) ≤ q :=
    (le_div_iff₀' h).mp
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)).trans a.le)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) y (v+l))
  rw [mul_pow,←pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ u (by omega))
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) e) (by positivity) (by positivity)

def determinantCost : ℝ := 17^12*(24*3072)

theorem det_price (n : ℕ) [NeZero n] :
    (17:ℝ)^slotCount n * (slotCount n * 3072) ≤ determinantCost^(n^4) := by
  have h : (3072:ℝ) ≤ 3072^(n^4) := le_self_pow₀ (by norm_num) (pow_ne_zero _ (NeZero.ne n))
  have e := Radial.slot_price n
  rw [determinantCost,mul_pow,mul_pow 24,←pow_mul,←slotCount_eq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by norm_num at e; exact e) h
    (by positivity) (by positivity)) (by positivity)

theorem probe_precision (p : 0 < q) (u : q ≤ 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ {n : ℕ} [NeZero n] {β : ℝ} {U : Config n},
    Magnetic.gaugeDensity β U ≠ 0 → ∀ l d : ℕ, K*(n^4+l) ≤ d →
    ∀ {k : ℕ} (s : Fin k → Slot n), k ≤ 4 → ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      |boostedVac (truncated d U) z s - boostedVac (Magnetic.overlap U) z s| ≤
        q^(n^4+l) := by
  have a : 512 ≤ determinantCost := by norm_num [determinantCost]
  have b : 1 ≤ determinantCost := by linarith
  obtain ⟨K,w,v⟩ := linear_precision (pow_pos p 2) b
  refine ⟨K,w,?_⟩
  intro n _ β U h l d e k s m z t y
  have f := v _ _ _ (pow_pos (NeZero.pos n) _) e
  have g : 512*(1023/1024:ℝ)^d ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (a.trans (le_self_pow₀ b (pow_ne_zero _ (NeZero.ne n)))) (by positivity)).trans
      (f.trans (pow_le_one₀ (by positivity) (pow_le_one₀ p.le u)))
  have r := balanced_op (magnetic_reachable h).cross
  apply (boost_change s m t y (by positivity) g r (cut_error h d)).trans
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [←pow_mul,mul_comm (n^4+l),pow_mul]
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right (det_price n) (by positivity)).trans f)

end ExactContacts.Sampling
