import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polynomial losses and Schwartz errors. The spatial length is exactly R+1.
The compact-test radius is its fourth root. -/
noncomputable section
open Filter
open scoped Topology
namespace ChargeLimit

def length (n : ℕ) : ℝ := n + 1
def radius (n : ℕ) : ℝ := √(√(length n))

lemma length_one (n : ℕ) : 1 ≤ length n := by simp [length]
lemma length_pos (n : ℕ) : 0 < length n := lt_of_lt_of_le zero_lt_one (length_one _)
lemma radius_one (n : ℕ) : 1 ≤ radius n := by simp [radius, length_one]
lemma radius_pos (n : ℕ) : 0 < radius n := lt_of_lt_of_le zero_lt_one (radius_one _)
lemma radius_sq (n : ℕ) : radius n ^ 2 = √(length n) := Real.sq_sqrt (Real.sqrt_nonneg _)
lemma radius_four (n : ℕ) : radius n ^ 4 = length n := by
  rw [show 4 = 2*2 by rfl, pow_mul, radius_sq, Real.sq_sqrt (length_pos n).le]

lemma length_top : Tendsto length atTop atTop :=
  tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    tendsto_natCast_atTop_atTop

lemma radius_top : Tendsto radius atTop atTop := by
  have hs : Tendsto (fun x : ℝ => √x) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b^2)] with x hx
    exact Real.le_sqrt_of_sq_le hx
  exact hs.comp (hs.comp length_top)

lemma fits (D : ℝ) : ∀ᶠ n in atTop, D * radius n ≤ length n := by
  filter_upwards [radius_top.eventually (eventually_ge_atTop D)] with n hn
  change D ≤ radius n at hn
  rw [← radius_four]
  calc
    _ ≤ radius n * radius n := mul_le_mul_of_nonneg_right hn (radius_pos _).le
    _ ≤ radius n ^ 4 := by
      rw [← sq]
      exact pow_le_pow_right₀ (radius_one _) (by decide)

lemma ratio_zero : Tendsto (fun n => radius n / √(length n)) atTop (𝓝 0) := by
  have he (n : ℕ) : radius n / √(length n) = (radius n)⁻¹ := by
    rw [← radius_sq, sq, div_eq_mul_inv, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (radius_pos n).ne', one_mul]
  simp_rw [he]
  exact radius_top.inv_tendsto_atTop

/-- A polynomial upper bound for a nonnegative quantity. -/
def Growth (u : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, u n ≤ C * length n ^ k

/-- A bound at every inverse length power. -/
def Rapid (u : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, length n ^ k * u n ≤ C

variable {a b : ℕ → ℝ}

lemma Growth.const (C : ℝ) : Growth (fun _ => C) :=
  ⟨0, |C|, abs_nonneg _, fun _ => by simpa using le_abs_self C⟩

lemma Growth.mono (ha : Growth a) (h : ∀ n, b n ≤ a n) : Growth b := by
  obtain ⟨k,C,hC,he⟩ := ha
  exact ⟨k,C,hC,fun n => (h n).trans (he n)⟩

lemma Growth.add (ha : Growth a) (hb : Growth b) : Growth fun n => a n + b n := by
  obtain ⟨j,C,hC,h⟩ := ha
  obtain ⟨k,D,hD,g⟩ := hb
  refine ⟨max j k, C+D, by positivity, fun n => ?_⟩
  rw [add_mul]
  exact add_le_add ((h n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (length_one n) (le_max_left _ _)) hC))
    ((g n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (length_one n) (le_max_right _ _)) hD))

lemma Growth.mul (ha : Growth a) (hb : Growth b) (hb0 : ∀ n, 0 ≤ b n) :
    Growth fun n => a n * b n := by
  obtain ⟨j,C,hC,h⟩ := ha
  obtain ⟨k,D,hD,g⟩ := hb
  refine ⟨j+k,C*D,by positivity,fun n => ?_⟩
  have := length_pos n
  refine (mul_le_mul (h n) (g n) (hb0 n) (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

lemma Growth.next (ha : Growth a) : Growth (fun n => a (n+1)) := by
  obtain ⟨j,C,hC,h⟩ := ha
  refine ⟨j,C*2^j,by positivity,fun n => (h _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (length_pos _).le
    (by simp only [length, Nat.cast_add, Nat.cast_one]; linarith [Nat.cast_nonneg (α:=ℝ) n]) j) hC

lemma Rapid.zero : Rapid (fun _ => 0) := fun _ => ⟨0,le_rfl,fun _ => by simp⟩

lemma Rapid.mono (ha : Rapid a) (h : ∀ n, b n ≤ a n) : Rapid b := by
  intro k
  obtain ⟨C,hC,he⟩ := ha k
  exact ⟨C,hC,fun n => (mul_le_mul_of_nonneg_left (h n)
    (pow_nonneg (length_pos n).le _)).trans (he n)⟩

lemma Rapid.add (ha : Rapid a) (hb : Rapid b) : Rapid fun n => a n + b n := by
  intro k
  obtain ⟨C,hC,h⟩ := ha k
  obtain ⟨D,hD,g⟩ := hb k
  exact ⟨C+D,by positivity,fun n => by rw [mul_add]; exact add_le_add (h n) (g n)⟩

lemma Rapid.mul_growth (ha : Rapid a) (ha0 : ∀ n, 0 ≤ a n) (hb : Growth b) :
    Rapid fun n => a n * b n := by
  intro k
  obtain ⟨j,D,hD,g⟩ := hb
  obtain ⟨C,hC,h⟩ := ha (k+j)
  refine ⟨D*C,by positivity,fun n => ?_⟩
  calc
    _ ≤ length n ^ k * (a n * (D * length n ^ j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (g n) (ha0 n))
        (pow_nonneg (length_pos n).le _)
    _ = D * (length n^(k+j) * a n) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h n) hD

lemma Rapid.growth_mul (ha : Rapid a) (ha0 : ∀ n, 0 ≤ a n) (hb : Growth b) :
    Rapid fun n => b n * a n := by
  simpa only [mul_comm] using ha.mul_growth ha0 hb

lemma Rapid.bounded (ha : Rapid a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, a n ≤ C := by
  simpa using ha 0

lemma Growth.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} (h : ∀ i ∈ s, Growth (f i)) :
    Growth fun n => ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Growth.const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma Rapid.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} (h : ∀ i ∈ s, Rapid (f i)) :
    Rapid fun n => ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rapid.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))


end ChargeLimit
