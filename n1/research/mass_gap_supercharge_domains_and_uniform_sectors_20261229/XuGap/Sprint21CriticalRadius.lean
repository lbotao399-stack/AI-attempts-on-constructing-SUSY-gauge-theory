import XuGap.Shrinking

/-!
# A variable test radius on Xu's original shrinking energy intervals

Sector (8) and the first line of Sector (9) suffice. The transfer estimate
is used at a single order N. The rate parameter a changes only the radius
in the local translation test, leaving the external energies untouched.
-/

noncomputable section
namespace XuGap.Sprint21

/-- W = 2^k. The initial radius in units of the initial energy is 4 W^10. -/
def base (k : ℕ) : ℕ := 10*k + 2

/-- Dimensionless test radius e R_n. -/
def size (a k n : ℕ) : ℝ := 2 ^ (base k + a*n)

/-- Four times the radius times the actual gap between successive bands. -/
def separation (a k n : ℕ) : ℝ := 2 ^ (base k + (a-1)*n)

/-- The critical transfer order depends on the growth of the test radius. -/
theorem transfer_budget {a N : ℕ} (hN : 25 ≤ N) (hr : 24*a ≤ (a-1)*N) (k n : ℕ) :
    ((2:ℝ)^k)^10 * size a k n ^ 24 ≤ separation a k n ^ N := by
  unfold size separation
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have h₁ := Nat.mul_le_mul_left (base k) hN
  have h₂ := Nat.mul_le_mul_right n hr
  rw [Nat.add_mul, Nat.add_mul]
  rw [show (a-1)*n*N = (a-1)*N*n by ring, show a*n*24 = 24*a*n by ring]
  unfold base at *
  omega

/-- Cost of the two intermediate-energy terms under the induction bound.
The original hook reading B can be zero. No inverse of a reading is used. -/
theorem derivative_step {B G e W Q V C T : ℝ} {N : ℕ}
    (he : 0 < e) (hw : 0 < W) (hq : 0 < Q)
    (hc : 0 ≤ C) (ht : 0 ≤ T) (hb : 0 ≤ B)
    (budget : W^10 * Q^24 ≤ V^N) (start : B ≤ e^5 / (W^5 * Q^12))
    (quad : G ≤ C * (Q/e)^4 * (B*B) + T * Q^4 * e^6 / V^N) :
    G ≤ (C+T) * e^6 / (W^10 * Q^20) := by
  refine quad.trans ?_
  calc
    _ ≤ C * (Q/e)^4 * (e^5 / (W^5 * Q^12) * (e^5 / (W^5 * Q^12))) +
          T * Q^4 * e^6 / (W^10 * Q^24) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul start start hb (by positivity)) (by positivity))
          (div_le_div_of_nonneg_left (by positivity) (by positivity) budget)
    _ = _ := by field_simp; ring

/-- Use the actual dyadic split at 2^m = W^2 Q^4. The energy denominator
costs at most two, only on the derivative term. -/
theorem split_step {E B G e W Q A S C T : ℝ}
    (he : 0 < e) (hw : 0 < W) (hq : 0 < Q) (ha : 0 < A) (hs : 0 ≤ S)
    (hl : e/2 ≤ E) (hu : E ≤ e) (hg : 0 ≤ G)
    (large : A^12 * S * (1 + 2*(C+T)) ≤ W)
    (grad : G ≤ (C+T) * e^6 / (W^10 * Q^20))
    (split : B ≤ S * (E^5 * (1 / (W^2 * Q^4))^3 + (W^2 * Q^4)^2 * G / E)) :
    B ≤ e^5 / (W^5 * (Q*A)^12) := by
  have hE : 0 < E := by linarith
  have hgrad := hg.trans grad
  refine split.trans ?_
  calc
    _ ≤ S * (e^5 * (1 / (W^2 * Q^4))^3 +
          (W^2 * Q^4)^2 * ((C+T) * e^6 / (W^10 * Q^20)) / (e/2)) := by gcongr
    _ = A^12 * S * (1 + 2*(C+T)) * (e^5 / (W^6 * (Q*A)^12)) := by
          field_simp
          ring
    _ ≤ W * (e^5 / (W^6 * (Q*A)^12)) :=
          mul_le_mul_of_nonneg_right large (by positivity)
    _ = _ := by field_simp; ring

/-- A fixed-order quadratic estimate, before optimizing the transfer split. -/
def Quadratic (B G : ℝ → ℝ) (e C T : ℝ) (a k N : ℕ) : Prop :=
  ∀ n, G (band e (n+1)) ≤
    C * (size a k n/e)^4 * (B (band e n) * B (band e n)) +
    T * size a k n ^ 4 * e^6 / separation a k n ^ N

def Split (B G : ℝ → ℝ) (e S : ℝ) : Prop :=
  ∀ E, 0 < E → E ≤ e → ∀ m : ℕ,
    B E ≤ S * (E^5 * (1/2:ℝ)^(3*m) + 2^(2*m) * G E / E)

/-- Uniform constants first, one starting energy last. This gives exponent
24 at (a,N) = (2,48) and exponent 300 at (25,25). -/
theorem critical_rate {B G : ℝ → ℝ} {e C T S : ℝ} {a k N : ℕ}
    (he : 0 < e) (hc : 0 ≤ C) (ht : 0 ≤ T) (hs : 0 ≤ S)
    (hB : ∀ x, 0 ≤ B x) (hG : ∀ x, 0 ≤ G x)
    (hN : 25 ≤ N) (hr : 24*a ≤ (a-1)*N)
    (large : ((2:ℝ)^a)^12 * S * (1 + 2*(C+T)) ≤ 2^k)
    (split : Split B G e S) (quad : Quadratic B G e C T a k N)
    (start : B e ≤ e^5 / (((2:ℝ)^k)^5 * size a k 0 ^ 12)) (n : ℕ) :
    B (band e n) ≤ e^5 / (((2:ℝ)^k)^5 * size a k n ^ 12) := by
  induction n with
  | zero => rwa [band_zero]
  | succ n ih =>
    have hq : 0 < size a k n := by unfold size; positivity
    have grad := derivative_step he (by positivity) hq hc ht (hB _)
      (transfer_budget hN hr k n) ih (quad n)
    have range := band_range he (n+1)
    have h := split _ (lt_of_lt_of_le (by positivity) range.1) range.2
      (2*k + 4*(base k + a*n))
    have hm : (2:ℝ)^(2*k + 4*(base k + a*n)) = ((2:ℝ)^k)^2 * size a k n ^ 4 := by
      unfold size
      rw [pow_add, ← pow_mul, ← pow_mul, Nat.mul_comm 2 k, Nat.mul_comm 4]
    rw [Nat.mul_comm 3, Nat.mul_comm 2 (2*k + _), pow_mul, pow_mul, one_div_pow, hm] at h
    have step : size a k (n+1) = size a k n * 2^a := by
      unfold size
      rw [Nat.mul_succ, ← Nat.add_assoc, pow_add]
    rw [step]
    exact split_step he (by positivity) hq (by positivity) hs range.1 range.2
      (hG _) large grad h

theorem limit_zero {B : ℝ → ℝ} {e : ℝ} {a k : ℕ} (ha : 2 ≤ a)
    (hb : 0 ≤ B (e/2)) (mono : ∀ n, B (e/2) ≤ B (band e n))
    (rate : ∀ n, B (band e n) ≤ e^5 / (((2:ℝ)^k)^5 * size a k n ^ 12)) :
    B (e/2) = 0 := by
  by_contra h
  have hp := lt_of_le_of_ne hb (Ne.symm h)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (e^5 / B (e/2)) (by norm_num : (1:ℝ) < 2)
  have bound : (2:ℝ)^n ≤ ((2:ℝ)^k)^5 * size a k n ^ 12 := by
    unfold size
    rw [← pow_mul, ← pow_mul, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have := Nat.mul_le_mul_right n ha
    omega
  have m := (le_div_iff₀ (by unfold size; positivity)).mp ((mono n).trans (rate n))
  exact (not_lt_of_ge m) (by rw [mul_comm]; exact (div_lt_iff₀ hp).mp (hn.trans_le bound))

end XuGap.Sprint21

#print axioms XuGap.Sprint21.transfer_budget
#print axioms XuGap.Sprint21.derivative_step
#print axioms XuGap.Sprint21.split_step
#print axioms XuGap.Sprint21.critical_rate
#print axioms XuGap.Sprint21.limit_zero
