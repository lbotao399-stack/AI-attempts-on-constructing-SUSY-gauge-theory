import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Finite algebra supporting the original same-law mixed contact correction,
per-share packet fees, and fixed-degree whole-component cost. The actual
conditional law, native support, scalar rates and Mixed.output hypotheses
are established analytically; none are inferred from these finite lemmas.
-/
namespace ColdMaskedQPacket
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def av (p f : ι → ℝ) : ℝ := ∑ i, p i * f i

lemma av_sub_const_mul (p f r : ι → ℝ) (q : ℝ) :
    av p (fun i => (f i - q) * r i) =
      av p (fun i => f i * r i) - q * av p r := by
  unfold av
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Conditional fiber identity with the covariance missing from an unweighted
tower applied to a product. Summing over the original held fibers preserves it. -/
theorem joint_tower (p f r : ι → ℝ) (q c g : ℝ) :
    av p (fun i => f i * r i) =
      c * av p r + (q-c) * av p r +
      (1-g) * av p (fun i => (f i-q)*r i) +
      g * (av p f-q) * av p r +
      g * (av p (fun i => f i*r i) - av p f * av p r) := by
  rw [av_sub_const_mul]
  ring

/-- Held constant R annihilates the conditional covariance. -/
theorem held_covariance_zero (p f : ι → ℝ) (r : ℝ) (hp : ∑ i, p i = 1) :
    av p (fun i => f i*r) - av p f * av p (fun _ => r) = 0 := by
  unfold av
  simp_rw [← mul_assoc, Finset.sum_mul]
  -- Recover the common constant from both sums.
  have hc : (∑ i : ι, p i * r) = r := by rw [← Finset.sum_mul, hp, one_mul]
  rw [hc]
  rw [← Finset.sum_mul]
  ring

/-- Two independent local draws from the *same* normalized conditional. -/
theorem replica_covariance (p f r : ι → ℝ) (hp : ∑ i, p i = 1) :
    (∑ i, ∑ j, p i * p j * (f i-f j)*(r i-r j)) =
      2 * (av p (fun i => f i*r i) - av p f * av p r) := by
  calc
    _ = ∑ i, ∑ j,
          ((p i*f i*r i)*p j-(p i*f i)*(p j*r j)-
           (p i*r i)*(p j*f j)+p i*(p j*f j*r j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hp]
      simp only [mul_one]
      simp_rw [← Finset.sum_mul]
      unfold av
      simp_rw [← mul_assoc]
      -- normalise the remaining p-only row
      rw [hp]
      ring

omit [Fintype ι] in
theorem covariance_tail (mf mr mfr df dr dfr : ℝ) :
    (mfr+dfr) - (mf+df)*(mr+dr) =
      (mfr-mf*mr) + dfr - df*mr-mf*dr-df*dr := by ring

omit [Fintype ι] in
theorem tail_majorant (a b t x y z u : ℝ)
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (ht : 0 ≤ t)
    (hx : |x| ≤ a*b*t) (hy : |y| ≤ a*t)
    (hz : |z| ≤ b*t) (hu : |u| ≤ a)
    (v : ℝ) (hv : |v| ≤ b) :
    |x-y*v-u*z-y*z| ≤ a*b*(3*t+t^2) := by
  calc
    _ ≤ |x| + |y*v| + |u*z| + |y*z| := by
      have h1 := abs_sub (x-y*v-u*z) (y*z)
      have h2 := abs_sub (x-y*v) (u*z)
      have h3 := abs_sub x (y*v)
      linarith
    _ ≤ a*b*t+(a*t)*b+a*(b*t)+(a*t)*(b*t) := by
      simp_rw [abs_mul]
      gcongr
    _ = _ := by ring

omit [Fintype ι] in
/-- Fixed-seed sharing pays a polynomial mark count by one log fee. -/
theorem share_fee (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    1 + (n:ℝ)*a ≤ (1+a)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+a by linarith)
    have h2 : 0 ≤ (n:ℝ)*a^2 := by positivity
    nlinarith

omit [Fintype ι] in
theorem combined_share_fee (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (n : ℕ) :
    (1+n*a)*(1+n*b)*(1+n*c) ≤ ((1+a)*(1+b)*(1+c))^n := by
  simp_rw [mul_pow]
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  gcongr
  · exact share_fee a ha n
  · exact share_fee b hb n
  · exact share_fee c hc n

omit [Fintype ι] in
/-- Original r=1 reserve applies only after the exact nonzero share test. -/
theorem forced_stamp (M : ℝ) (n : ℕ) (hM : 0 ≤ M) (hn : 1 ≤ n) :
    Real.exp (-M*(n:ℝ)) ≤ Real.exp (-M) := by
  apply Real.exp_le_exp.mpr
  have hh : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith

omit [Fintype ι] in
theorem whole_grade_cost (T C D H : ℝ) (d : ℕ)
    (hT : 0 ≤ T) (_hC : 0 ≤ C) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (h : T ≤ C*(1+D)) :
    ((1+H)*(1+T))^d ≤ ((1+H)*(1+C))^d*(1+D)^d := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity) _ d
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith

omit [Fintype ι] in
/-- The literal original polyPrice at order zero retains exp epsilon. -/
theorem original_ceiling_zero (ε M Γ : ℝ) :
    ((ε⁻¹)^0 * (0:ℝ)^0 * Real.exp ε * Real.exp (-ε*0-M)) *
       (Γ * (1/2:ℝ)^0 * (1-1/2:ℝ)⁻¹) =
      2*Real.exp ε*Γ*Real.exp (-M) := by
  simp
  ring

omit [Fintype ι] in
theorem two_mark_geometric (q : ℝ) (n : ℕ) :
    (1-q)^3 * (∑ m ∈ Finset.range (n+1), ((m:ℝ)+1)*((m:ℝ)+2)*q^m) =
      2-q^(n+1)*(((n:ℝ)+2)*((n:ℝ)+3) -
        2*((n:ℝ)+1)*((n:ℝ)+3)*q +
        ((n:ℝ)+1)*((n:ℝ)+2)*q^2) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    rw [pow_succ q (n+1)]
    ring

omit [Fintype ι] in
/-- Choose proof-only marks from a genuine extra budget, no physical radius. -/
theorem two_mark_margin (r a b c η : ℝ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : 4*r*(1+a+b+c) ≤ η) :
    r*a+r*b+r^2*c ≤ η := by
  have hs : r^2 ≤ r := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hs hc
  have hd : 0 ≤ r*(1+a+b+c) := by positivity
  nlinarith

omit [Fintype ι] in
theorem quarter_exit (A B E : ℝ) (hB : B ≤ A/4) (hE : E ≤ A/4) :
    -A+B+E ≤ -A/2 := by linarith

#print axioms av_sub_const_mul
#print axioms joint_tower
#print axioms held_covariance_zero
#print axioms replica_covariance
#print axioms covariance_tail
#print axioms tail_majorant
#print axioms share_fee
#print axioms combined_share_fee
#print axioms forced_stamp
#print axioms whole_grade_cost
#print axioms original_ceiling_zero
#print axioms two_mark_geometric
#print axioms two_mark_margin
#print axioms quarter_exit
end ColdMaskedQPacket
