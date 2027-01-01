import ExactContacts.ProbeError
import ExactContacts.SampleCost
import ExactContacts.SamplePair

/-!
# Absorbing the polynomial sample cost at linear depth
-/

noncomputable section
namespace ExactContacts.Sampling

open scoped Matrix Matrix.L2OpNorm
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap ExactContacts.Marked
variable {n : ℕ} [NeZero n] {k d : ℕ} {β z r : ℝ} {A B : Op n} {U : Config n}
open XuGap.OriginalMeasure
variable {ε q : ℝ}

def nodePrice : ℝ := 8*48^9

theorem price_ge : 1 ≤ nodePrice := by norm_num [nodePrice]

theorem number_bound (n : ℕ) [NeZero n] : ((slotCount n + 1 : ℕ):ℝ) ≤ 48^(n^4) := by
  have h : (slotCount n:ℝ) ≤ 24^(n^4) := by simpa only [show (12:ℝ)*2 = 24 by norm_num] using Radial.slot_price n
  have u : (1:ℝ) ≤ 24^(n^4) := one_le_pow₀ (by norm_num)
  have k : (2:ℝ) ≤ 2^(n^4) := le_self_pow₀ (by norm_num) (pow_ne_zero _ (NeZero.ne n))
  rw [show (48:ℝ) = 2*24 by norm_num,mul_pow,Nat.cast_add,Nat.cast_one]
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_right k (by positivity))

theorem node_price (n : ℕ) [NeZero n] (h : k ≤ 4) :
    let m := ((slotCount n + 1 : ℕ) : ℝ)
    2*m*m^(2*k)*4 ≤ nodePrice^(n^4) := by
  intro m
  rw [show 2*m*m^(2*k)*4 = 8*m^(2*k+1) by ring,nodePrice,mul_pow]
  have a : (1:ℝ) ≤ m := by unfold m; simp
  apply mul_le_mul (le_self_pow₀ (by norm_num) (pow_ne_zero _ (NeZero.ne n))) _
    (by positivity) (by positivity)
  apply (pow_le_pow_right₀ a (by omega : 2*k+1 ≤ 9)).trans
  apply (pow_le_pow_left₀ (zero_le_one.trans a) (number_bound n) _).trans_eq
  rw [←pow_mul,mul_comm, pow_mul]

theorem allocate (p : 0 < q) (t : q ≤ 1) (w : 1 ≤ r) :
    0 < q/r ∧ q/r ≤ 1 ∧ ∀ v l : ℕ, r^v*(q/r)^(v+l) ≤ q^(v+l) := by
  have y := zero_lt_one.trans_le w
  refine ⟨by positivity,(div_le_one y).mpr (t.trans w),fun v l => ?_⟩
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w (by omega : v ≤ v+l))
    (by positivity : 0 ≤ (q/r)^(v+l))).trans_eq
  rw [← mul_pow,mul_div_cancel₀ _ y.ne']

theorem paid_sample {F G : ℝ → ℝ} {w : ℝ} (p : 0 ≤ w)
    (a : 0 ≤ ε) (h : k ≤ 4) (n : ℕ) [NeZero n]
    (e : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → |F z - G z| ≤ w*(4*ε)) :
    let m := slotCount n + 1
    |sample m k F - sample m k G| ≤ w * (nodePrice^(n^4)*ε) := by
  intro m
  apply (sample_error (Nat.succ_pos _) (fun z u v => e z ((sq_nonneg _).trans u) v)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (node_price n h) a) p)
  exact le_of_eq (by ring)

end ExactContacts.Sampling
