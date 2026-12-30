import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Products §4 (8)--(9): purely quantitative assembly of the scalar Taylor
remainder. The supplied cost and remainder bounds must concern the *same*
unmarked integration, original scalar readout and short-lift decisions.
No estimate for those physical suppliers is inferred here.
-/
open scoped BigOperators
noncomputable section
namespace Step16Contact

/-- A finite scalar support of cover n reads residual profiles.
If no short lift is allowed, the support diameter has a fixed lower bound δ;
the direct estimate can be paid by the same Taylor-gain majorant. -/
theorem nonlift_remainder_bound {p : ℕ} {δ ρ K : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hwide : δ ≤ (1 + (n : ℝ)) * ρ)
    {R : ℂ} (hR : ‖R‖ ≤ K) :
    ‖R‖ ≤ (K / δ ^ p) * ((1 + (n : ℝ)) * ρ) ^ p := by
  have hδp : 0 < δ ^ p := pow_pos hδ _
  have hpow : δ ^ p ≤ ((1 + (n : ℝ)) * ρ) ^ p := by gcongr
  apply hR.trans
  calc
    K = (K / δ ^ p) * δ ^ p := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (div_nonneg hK hδp.le)

/-- Explicit cover payment. Each cover may have its own root set, as in the
actual support count of Products §4. weight n is the left-over absolute
cover majorant *before* throwing away the physical support constraints.
d = w_I+1 for an even nonnegative-weight list, and d=0 for an even
negative-weight list (no Taylor subtraction). raw retains every sign;
we bound the absolute sum only for payment, not for the actual functional. -/
theorem finiteCoverRemainder {R : Type*} (covers : Finset ℕ)
    (roots : ℕ → Finset R) (raw res : ℕ → R → ℂ)
    (weight : ℕ → ℝ) (d : ℕ) (M A B ρ C : ℝ)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hweight : ∀ n ∈ covers, 0 ≤ weight n)
    (hcount : ∀ n ∈ covers, (roots n).card ≤ B * M^4 * (1 + (n : ℝ))^4)
    (hraw : ∀ n ∈ covers, ∀ r ∈ roots n, ‖raw n r‖ ≤ A * weight n)
    (hres : ∀ n ∈ covers, ∀ r ∈ roots n,
        ‖res n r‖ ≤ (1 + (n : ℝ))^d * ρ^d)
    (hsum : ∑ n ∈ covers, weight n * (1 + (n : ℝ))^(d+4) ≤ C) :
    ‖∑ n ∈ covers, ∑ r ∈ roots n, raw n r * res n r‖ ≤
      B * M^4 * A * ρ^d * C := by
  classical
  calc
    ‖∑ n ∈ covers, ∑ r ∈ roots n, raw n r * res n r‖ ≤
        ∑ n ∈ covers, ‖∑ r ∈ roots n, raw n r * res n r‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ covers, B * M^4 * A * ρ^d * (weight n * (1 + (n : ℝ))^(d+4)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hp : 0 ≤ (1 + (n : ℝ))^d * ρ^d := by positivity
      calc
        ‖∑ r ∈ roots n, raw n r * res n r‖ ≤ ∑ r ∈ roots n, ‖raw n r * res n r‖ :=
          norm_sum_le _ _
        _ ≤ ∑ r ∈ roots n, A * weight n * ((1 + (n : ℝ))^d * ρ^d) := by
          apply Finset.sum_le_sum
          intro r hr
          rw [norm_mul]
          exact mul_le_mul (hraw n hn r hr) (hres n hn r hr)
            (norm_nonneg _) (mul_nonneg hA (hweight n hn))
        _ = (roots n).card * (A * weight n * ((1 + (n : ℝ))^d * ρ^d)) := by
          simp
        _ ≤ B * M^4 * (1 + (n : ℝ))^4 * (A * weight n * ((1 + (n : ℝ))^d * ρ^d)) :=
          mul_le_mul_of_nonneg_right (hcount n hn)
            (mul_nonneg (mul_nonneg hA (hweight n hn)) hp)
        _ = B * M^4 * A * ρ^d * (weight n * (1 + (n : ℝ))^(d+4)) := by
          rw [pow_add]
          ring
    _ = B * M^4 * A * ρ^d *
        (∑ n ∈ covers, weight n * (1 + (n : ℝ))^(d+4)) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Original scalar readouts generally have many supported
terms at each root, not just one summand. This version retains all such
terms with the per-root absolute support budget of (6).
The history index H can include the actual derivative assignment,
support/cover choices, and the original graded sign in raw. -/
theorem finiteHistoryCoverRemainder {R H : Type*} (covers : Finset ℕ)
    (roots : ℕ → Finset R) (history : ℕ → R → Finset H)
    (raw res : ℕ → R → H → ℂ) (weight : ℕ → ℝ) (d : ℕ)
    (M A B ρ C : ℝ)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hweight : ∀ n ∈ covers, 0 ≤ weight n)
    (hcount : ∀ n ∈ covers, (roots n).card ≤ B * M^4 * (1 + (n : ℝ))^4)
    (hraw : ∀ n ∈ covers, ∀ r ∈ roots n,
        (∑ h ∈ history n r, ‖raw n r h‖) ≤ A * weight n)
    (hres : ∀ n ∈ covers, ∀ r ∈ roots n, ∀ h ∈ history n r,
        ‖res n r h‖ ≤ (1 + (n : ℝ))^d * ρ^d)
    (hsum : ∑ n ∈ covers, weight n * (1 + (n : ℝ))^(d+4) ≤ C) :
    ‖∑ n ∈ covers, ∑ r ∈ roots n, ∑ h ∈ history n r, raw n r h * res n r h‖ ≤
      B * M^4 * A * ρ^d * C := by
  classical
  have hroot (n : ℕ) (hn : n ∈ covers) (r : R) (hr : r ∈ roots n) :
      ‖∑ h ∈ history n r, raw n r h * res n r h‖ ≤
        A * weight n * ((1 + (n : ℝ))^d * ρ^d) := by
    calc
      ‖∑ h ∈ history n r, raw n r h * res n r h‖ ≤
          ∑ h ∈ history n r, ‖raw n r h * res n r h‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ history n r, ‖raw n r h‖ * ((1 + (n : ℝ))^d * ρ^d) := by
        apply Finset.sum_le_sum
        intro h hh
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hres n hn r hr h hh) (norm_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hraw n hn r hr) (by positivity)
  calc
    ‖∑ n ∈ covers, ∑ r ∈ roots n, ∑ h ∈ history n r, raw n r h * res n r h‖ ≤
        ∑ n ∈ covers, ‖∑ r ∈ roots n, ∑ h ∈ history n r, raw n r h * res n r h‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ covers, B * M^4 * A * ρ^d * (weight n * (1 + (n : ℝ))^(d+4)) := by
      apply Finset.sum_le_sum
      intro n hn
      calc
        ‖∑ r ∈ roots n, ∑ h ∈ history n r, raw n r h * res n r h‖ ≤
            ∑ r ∈ roots n, ‖∑ h ∈ history n r, raw n r h * res n r h‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ roots n, A * weight n * ((1 + (n : ℝ))^d * ρ^d) :=
          Finset.sum_le_sum (hroot n hn)
        _ = (roots n).card * (A * weight n * ((1 + (n : ℝ))^d * ρ^d)) := by simp
        _ ≤ B * M^4 * (1 + (n : ℝ))^4 * (A * weight n * ((1 + (n : ℝ))^d * ρ^d)) :=
          mul_le_mul_of_nonneg_right (hcount n hn)
            (mul_nonneg (mul_nonneg hA (hweight n hn)) (by positivity))
        _ = B * M^4 * A * ρ^d * (weight n * (1 + (n : ℝ))^(d+4)) := by
          rw [pow_add]
          ring
    _ = B * M^4 * A * ρ^d * (∑ n ∈ covers, weight n * (1 + (n : ℝ))^(d+4)) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Actual nonnegative-weight exponent of Products §4:
M^4 from root count, M^(w-4+1/20) from (6),
and M^(-(w+1)) b^(2(w+1)) from the Taylor remainder. -/
theorem exponent_cancel (M b : ℝ) (w : ℕ) (hM : 0 < M) :
    M^4 * M^((w : ℝ)-4+1/20) * (b^2/M)^(w+1) =
      M^(-19/20 : ℝ) * b^(2*(w+1)) := by
  rw [div_pow, ← pow_mul]
  calc
    M^4 * M^((w : ℝ)-4+1/20) * (b^(2*(w+1)) / M^(w+1)) =
        (M^4 * M^((w : ℝ)-4+1/20) / M^(w+1)) * b^(2*(w+1)) := by ring
    _ = _ := by
      congr 1
      rw [← Real.rpow_natCast M 4, ← Real.rpow_natCast M (w+1),
        ← Real.rpow_add hM, ← Real.rpow_sub hM]
      congr 1
      push_cast
      ring

/-- The spare fixed power of b costs at most M^(1/20), hence the
nonnegative-weight list has the M^(-9/10) scalar-tail exponent in (9). -/
theorem exponent_pay (M b C : ℝ) (w : ℕ) (hM : 0 < M)
    (hgrowth : b^(2*(w+1)) ≤ C * M^(1/20 : ℝ)) :
    M^4 * M^((w : ℝ)-4+1/20) * (b^2/M)^(w+1) ≤ C * M^(-9/10 : ℝ) := by
  rw [exponent_cancel M b w hM]
  calc
    M^(-19/20 : ℝ) * b^(2*(w+1)) ≤ M^(-19/20 : ℝ) * (C * M^(1/20 : ℝ)) :=
      mul_le_mul_of_nonneg_left hgrowth (Real.rpow_nonneg hM.le _)
    _ = C * (M^(-19/20 : ℝ) * M^(1/20 : ℝ)) := by ring
    _ = C * M^(-9/10 : ℝ) := by
      rw [← Real.rpow_add hM]
      congr 2
      ring

/-- Actual positive-weight scale payment from the original per-root
weighted support cost, joint Taylor-remainder estimate, and b-growth.
The conclusion is the bound C'_{I,B} M^(-9/10) preceding (9).
A and B are the fixed-list constants of the root/cost estimates; D is the
fixed scalar constant for growth of b. -/
theorem finiteHistoryScalePayment {R H : Type*} (covers : Finset ℕ)
    (roots : ℕ → Finset R) (history : ℕ → R → Finset H)
    (raw res : ℕ → R → H → ℂ) (weight : ℕ → ℝ) (w : ℕ)
    (M A B b C D : ℝ)
    (hM : 0 < M) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hweight : ∀ n ∈ covers, 0 ≤ weight n)
    (hcount : ∀ n ∈ covers, (roots n).card ≤ B * M^4 * (1 + (n : ℝ))^4)
    (hraw : ∀ n ∈ covers, ∀ r ∈ roots n,
        (∑ h ∈ history n r, ‖raw n r h‖) ≤
          (A * M^((w : ℝ)-4+1/20)) * weight n)
    (hres : ∀ n ∈ covers, ∀ r ∈ roots n, ∀ h ∈ history n r,
        ‖res n r h‖ ≤ (1 + (n : ℝ))^(w+1) * (b^2/M)^(w+1))
    (hsum : ∑ n ∈ covers, weight n * (1 + (n : ℝ))^(w+1+4) ≤ C)
    (hgrowth : b^(2*(w+1)) ≤ D * M^(1/20 : ℝ)) :
    ‖∑ n ∈ covers, ∑ r ∈ roots n, ∑ h ∈ history n r, raw n r h * res n r h‖ ≤
      B * A * C * D * M^(-9/10 : ℝ) := by
  have hA' : 0 ≤ A * M^((w : ℝ)-4+1/20) := mul_nonneg hA (Real.rpow_nonneg hM.le _)
  have hρ : 0 ≤ b^2/M := div_nonneg (sq_nonneg b) hM.le
  calc
    _ ≤ B * M^4 * (A * M^((w : ℝ)-4+1/20)) * (b^2/M)^(w+1) * C :=
      finiteHistoryCoverRemainder covers roots history raw res weight (w+1)
        M (A * M^((w : ℝ)-4+1/20)) B (b^2/M) C hM.le hA' hB hρ
        hweight hcount hraw hres hsum
    _ = B * A * C * (M^4 * M^((w : ℝ)-4+1/20) * (b^2/M)^(w+1)) := by ring
    _ ≤ B * A * C * (D * M^(-9/10 : ℝ)) :=
      mul_le_mul_of_nonneg_left (exponent_pay M b D w hM hgrowth) (by positivity)
    _ = _ := by ring

/-- Negative integral weight (w_I ≤ -1): no Taylor gain needed. -/
theorem exponent_pay_negative (M : ℝ) (w : ℤ) (hM : 1 ≤ M) (hw : w ≤ -1) :
    M^4 * M^((w : ℝ)-4+1/20) ≤ M^(-19/20 : ℝ) := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  rw [← Real.rpow_natCast M 4, ← Real.rpow_add hMpos]
  apply Real.rpow_le_rpow_of_exponent_le hM
  have hw' : (w : ℝ) ≤ -1 := by exact_mod_cast hw
  push_cast
  linarith

/-- Finite geometric sum, proved here with the existing small toolchain. -/
theorem finiteGeom_bound (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    (∑ i ∈ Finset.range N, q ^ i) ≤ 1 / (1 - q) := by
  have he : (∑ i ∈ Finset.range N, q ^ i) * (1-q) = 1 - q^N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
  rw [he]
  have : 0 ≤ q^N := pow_nonneg hq _
  linarith

/-- The physical schedule has L_(s+1) ≥ 3. This derives the geometric
growth rather than replacing a variable ratio by a fixed one. -/
theorem schedule_growth (M : ℕ → ℝ) (hM : ∀ j, 1 ≤ M j)
    (hstep : ∀ j, 3 * M j ≤ M (j+1)) (j k : ℕ) :
    M j * (3:ℝ)^k ≤ M (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        M j * (3:ℝ)^(k+1) = 3 * (M j * (3:ℝ)^k) := by rw [pow_succ]; ring
        _ ≤ 3 * M (j+k) := by gcongr
        _ ≤ M (j+(k+1)) := by simpa [Nat.add_assoc] using hstep (j+k)

/-- For any positive exponent r, the finite tail starting at j is
controlled by the physical scale M_j. -/
theorem schedule_tail_bound (M : ℕ → ℝ) (hM : ∀ j, 1 ≤ M j)
    (hstep : ∀ j, 3 * M j ≤ M (j+1))
    (r : ℝ) (hr : 0 < r) (j N : ℕ) :
    (∑ k ∈ Finset.range N, (M (j+k))^(-r)) ≤
      (M j)^(-r) / (1 - (3:ℝ)^(-r)) := by
  have hMpos : 0 < M j := lt_of_lt_of_le zero_lt_one (hM j)
  have hq : 0 ≤ (3:ℝ)^(-r) := Real.rpow_nonneg (by norm_num) _
  have hq1 : (3:ℝ)^(-r) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hr)
  calc
    (∑ k ∈ Finset.range N, (M (j+k))^(-r)) ≤
        ∑ k ∈ Finset.range N, ((M j) * (3:ℝ)^k)^(-r) := by
      apply Finset.sum_le_sum
      intro k _
      apply Real.rpow_le_rpow_of_nonpos (by positivity)
        (schedule_growth M hM hstep j k) (by linarith)
    _ = ∑ k ∈ Finset.range N, (M j)^(-r) * ((3:ℝ)^(-r))^k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Real.mul_rpow hMpos.le (by positivity),
        ← Real.rpow_natCast_mul (by norm_num), mul_comm (↑k : ℝ) (-r),
        Real.rpow_mul_natCast (by norm_num)]
    _ = (M j)^(-r) * (∑ k ∈ Finset.range N, ((3:ℝ)^(-r))^k) := by
      rw [Finset.mul_sum]
    _ ≤ (M j)^(-r) * (1 / (1 - (3:ℝ)^(-r))) :=
      mul_le_mul_of_nonneg_left (finiteGeom_bound ((3:ℝ)^(-r)) hq hq1 N)
        (Real.rpow_nonneg hMpos.le _)
    _ = _ := by ring

/-- Equation (9): the common-step omega-weighted sum and the
unmatched physical-start tail have the claimed M_(t-1)^(-1/20) rate.
We express the finite unmatched tail as a range starting at t.
The omega ratio is kept exactly M_s^(1/20) * M_(t-1)^(-1/20). -/
theorem scalarComparisonTail (M : ℕ → ℝ) (hM : ∀ j, 1 ≤ M j)
    (hstep : ∀ j, 3 * M j ≤ M (j+1)) (t N : ℕ) :
    (∑ s ∈ Finset.range (t+1),
       (M s)^(-9/10 : ℝ) * ((M s)^(1/20 : ℝ) * (M t)^(-1/20 : ℝ))) +
       (∑ k ∈ Finset.range N, (M ((t+1)+k))^(-9/10 : ℝ)) ≤
        (M t)^(-1/20 : ℝ) *
          (1 / (1 - (3:ℝ)^(-17/20 : ℝ)) +
            1 / (1 - (3:ℝ)^(-9/10 : ℝ))) := by
  have hMpos (j : ℕ) : 0 < M j := lt_of_lt_of_le zero_lt_one (hM j)
  have hq17 : (3:ℝ)^(-17/20 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hq9 : (3:ℝ)^(-9/10 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h0 (r : ℝ) (hr : 0 < r) : M 0 ^ (-r) ≤ 1 := by
    simpa using (Real.rpow_le_rpow_of_exponent_le (hM 0) (show -r ≤ 0 by linarith))
  have common : (∑ s ∈ Finset.range (t+1),
       (M s)^(-9/10 : ℝ) * ((M s)^(1/20 : ℝ) * (M t)^(-1/20 : ℝ))) ≤
      (M t)^(-1/20 : ℝ) * (1 / (1 - (3:ℝ)^(-17/20 : ℝ))) := by
    calc
      _ = (∑ s ∈ Finset.range (t+1), (M s)^(-17/20 : ℝ)) * (M t)^(-1/20 : ℝ) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s _
        rw [← mul_assoc, ← Real.rpow_add (hMpos s)]
        congr 2
        norm_num
      _ ≤ (M 0 ^ (- (17/20 : ℝ)) / (1 - (3:ℝ)^(-(17/20 : ℝ)))) *
            (M t)^(-1/20 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hMpos t).le _)
        simpa [Nat.zero_add, neg_div] using schedule_tail_bound M hM hstep (17/20 : ℝ)
          (by norm_num) 0 (t+1)
      _ ≤ (1 / (1 - (3:ℝ)^(-17/20 : ℝ))) * (M t)^(-1/20 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hMpos t).le _)
        simpa [neg_div] using div_le_div_of_nonneg_right (h0 (17/20 : ℝ) (by norm_num)) (sub_nonneg.mpr hq17.le)
      _ = _ := mul_comm _ _
  have hmono : M t ≤ M (t+1) := (le_mul_of_one_le_left (hMpos t).le (by norm_num)).trans (hstep t)
  have htail : M (t+1)^(-9/10 : ℝ) ≤ M t^(-1/20 : ℝ) :=
    (Real.rpow_le_rpow_of_nonpos (hMpos t) hmono (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (hM t) (by norm_num))
  have tail : (∑ k ∈ Finset.range N, (M ((t+1)+k))^(-9/10 : ℝ)) ≤
      (M t)^(-1/20 : ℝ) * (1 / (1 - (3:ℝ)^(-9/10 : ℝ))) := by
    calc
      _ ≤ M (t+1)^(-9/10 : ℝ) / (1 - (3:ℝ)^(-9/10 : ℝ)) := by
        simpa [neg_div] using schedule_tail_bound M hM hstep (9/10 : ℝ) (by norm_num) (t+1) N
      _ ≤ M t^(-1/20 : ℝ) / (1 - (3:ℝ)^(-9/10 : ℝ)) :=
        div_le_div_of_nonneg_right htail (sub_nonneg.mpr hq9.le)
      _ = _ := by ring
  exact (add_le_add common tail).trans_eq (by ring)

#print axioms nonlift_remainder_bound
#print axioms finiteCoverRemainder
#print axioms finiteHistoryCoverRemainder
#print axioms finiteHistoryScalePayment
#print axioms exponent_cancel
#print axioms exponent_pay
#print axioms exponent_pay_negative
#print axioms schedule_tail_bound
#print axioms scalarComparisonTail
end Step16Contact
