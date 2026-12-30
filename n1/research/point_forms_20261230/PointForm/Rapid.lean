import Mathlib

/-! # Rapid decay along a function

`Rapid S w m M θ`: on the set `S` the numbers `M x` decay faster than every power of `θ x`, up to one fixed power `w x ^ m` of a weight. The functions `θ` with
this property are closed under sums, multiples and smaller functions. -/

noncomputable section

namespace PointForm

variable {X : Type*} {S : Set X} {w : X → ℝ} {m : ℕ} {M : X → ℂ} {θ η : X → ℝ}

/-- Decay faster than every power of `θ`, with a fixed power of `w`. -/
def Rapid (S : Set X) (w : X → ℝ) (m : ℕ) (M : X → ℂ) (θ : X → ℝ) : Prop :=
  ∀ n : ℕ, ∃ C, 0 ≤ C ∧ ∀ x ∈ S, |θ x| ^ n * ‖M x‖ ≤ C * w x ^ m

theorem Rapid.mono (h : Rapid S w m M θ) (le : ∀ x ∈ S, |η x| ≤ |θ x|) : Rapid S w m M η := fun n => by
  obtain ⟨C, C0, hC⟩ := h n
  exact ⟨C, C0, fun x hx => (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (le x hx) n) (norm_nonneg _)).trans (hC x hx)⟩

theorem Rapid.add (h : Rapid S w m M θ) (k : Rapid S w m M η) : Rapid S w m M fun x => θ x + η x := fun n => by
  obtain ⟨C, C0, hC⟩ := h n
  obtain ⟨D, D0, hD⟩ := k n
  refine ⟨2 ^ (n - 1) * (C + D), by positivity, fun x hx => ?_⟩
  have p : |θ x + η x| ^ n ≤ 2 ^ (n - 1) * (|θ x| ^ n + |η x| ^ n) :=
    (pow_le_pow_left₀ (abs_nonneg _) (abs_add _ _) n).trans (add_pow_le (abs_nonneg _) (abs_nonneg _) n)
  calc _ ≤ 2 ^ (n - 1) * (|θ x| ^ n + |η x| ^ n) * ‖M x‖ := mul_le_mul_of_nonneg_right p (norm_nonneg _)
    _ = 2 ^ (n - 1) * (|θ x| ^ n * ‖M x‖ + |η x| ^ n * ‖M x‖) := by ring
    _ ≤ 2 ^ (n - 1) * (C * w x ^ m + D * w x ^ m) := mul_le_mul_of_nonneg_left (add_le_add (hC x hx) (hD x hx)) (by positivity)
    _ = _ := by ring

theorem Rapid.smul (h : Rapid S w m M θ) (c : ℝ) : Rapid S w m M fun x => c * θ x := fun n => by
  obtain ⟨C, C0, hC⟩ := h n
  refine ⟨|c| ^ n * C, by positivity, fun x hx => ?_⟩
  rw [abs_mul, mul_pow, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x hx) (by positivity)

theorem Rapid.zero (h : Rapid S w m M θ) : Rapid S w m M fun _ => 0 := h.mono fun x _ => by rw [abs_zero]; exact abs_nonneg _

theorem Rapid.sum {ι : Type*} (s : Finset ι) {θ : ι → X → ℝ} (z : Rapid S w m M fun _ => 0) (h : ∀ i ∈ s, Rapid S w m M (θ i)) :
    Rapid S w m M fun x => ∑ i ∈ s, θ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using z
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A bounded function gives nothing new. -/
theorem Rapid.one (h : ∃ C, 0 ≤ C ∧ ∀ x ∈ S, ‖M x‖ ≤ C * w x ^ m) : Rapid S w m M fun _ => 1 := fun n => by
  obtain ⟨C, C0, hC⟩ := h
  exact ⟨C, C0, fun x hx => by rw [abs_one, one_pow, one_mul]; exact hC x hx⟩

theorem Rapid.congr_smul {N : X → ℂ} (h : Rapid S w m M θ) {c : ℝ} (e : ∀ x ∈ S, ‖N x‖ ≤ c * ‖M x‖) (c0 : 0 ≤ c) : Rapid S w m N θ := fun n => by
  obtain ⟨C, C0, hC⟩ := h n
  refine ⟨c * C, by positivity, fun x hx => ?_⟩
  calc _ ≤ |θ x| ^ n * (c * ‖M x‖) := mul_le_mul_of_nonneg_left (e x hx) (by positivity)
    _ = c * (|θ x| ^ n * ‖M x‖) := by ring
    _ ≤ c * (C * w x ^ m) := mul_le_mul_of_nonneg_left (hC x hx) c0
    _ = _ := by ring

end PointForm
