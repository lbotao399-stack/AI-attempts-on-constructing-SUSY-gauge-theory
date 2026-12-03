import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Finite path components of a cut oriented cycle, with an independent
root site for every component. Repeated sites are allowed throughout. -/
namespace D10.ScalarForest
open scoped BigOperators

variable {X K : Type*}

/-- Sum of successive edge weights at all vertices following a fixed root. -/
def path (sites : Finset X) (w : K → X → X → ℝ) : List K → X → ℝ
  | [], _ => 1
  | e :: es, x => ∑ y ∈ sites, w e x y * path sites w es y

/-- Root each path independently, including paths with zero remaining edges. -/
def forest (sites : Finset X) (w : K → X → X → ℝ) : List (List K) → ℝ
  | [] => 1
  | es :: rest => (∑ x ∈ sites, path sites w es x) * forest sites w rest

/-- As above, but with a prescribed terminal weight. The next independent
component can thus be nested inside every sum of the current component. -/
def pathTail (sites : Finset X) (w : K → X → X → ℝ) (t : ℝ) : List K → X → ℝ
  | [], _ => t
  | e :: es, x => ∑ y ∈ sites, w e x y * pathTail sites w t es y

def jointForest (sites : Finset X) (w : K → X → X → ℝ) : List (List K) → ℝ
  | [] => 1
  | es :: rest => ∑ x ∈ sites, pathTail sites w (jointForest sites w rest) es x

theorem path_terminal (sites : Finset X) (w : K → X → X → ℝ) (t : ℝ)
    (es : List K) (x : X) : pathTail sites w t es x = path sites w es x * t := by
  induction es generalizing x with
  | nil => simp [pathTail, path]
  | cons e es ih => simp only [pathTail, path, ih, ← mul_assoc, Finset.sum_mul]

/-- Factorization proved from nested finite sums, without excluding collisions
between vertices in the same component or across components. -/
theorem factor_components (sites : Finset X) (w : K → X → X → ℝ)
    (parts : List (List K)) : jointForest sites w parts = forest sites w parts := by
  induction parts with
  | nil => rfl
  | cons es rest ih => simp only [jointForest, forest, ih, path_terminal, Finset.sum_mul]

def edges : List (List K) → ℕ
  | [] => 0
  | es :: rest => es.length + edges rest

/-- One cut is designated as the break of the oriented cycle. The remaining
edges, in cyclic order, are `some edge` when kept and `none` when cut.
Consecutive cuts create singleton-site paths; the returned empty edge lists
must be retained in the independent-root sum. -/
def split (acc : List K) : List (Option K) → List (List K)
  | [] => [acc.reverse]
  | none :: es => acc.reverse :: split [] es
  | some e :: es => split (e :: acc) es

/-- Count all components and all retained edges at once. -/
theorem cut_counts (acc : List K) (es : List (Option K)) :
    (split acc es).length = es.countP Option.isNone + 1 ∧
    edges (split acc es) + es.countP Option.isNone = acc.length + es.length := by
  induction es generalizing acc with
  | nil => simp [split, edges]
  | cons e es ih =>
    cases e with
    | none =>
      have h := ih ([] : List K)
      simp [split, edges] at h ⊢
      omega
    | some e =>
      have h := ih (e :: acc)
      simp [split] at h ⊢
      omega

/-- Every nonnegative path is summable by one row price per edge. -/
theorem path_bounds (sites : Finset X) (w : K → X → X → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ e x y, 0 ≤ w e x y)
    (rows : ∀ e x, ∑ y ∈ sites, w e x y ≤ C) (es : List K) (x : X) :
    0 ≤ path sites w es x ∧ path sites w es x ≤ C^es.length := by
  induction es generalizing x with
  | nil => simp [path]
  | cons e es ih =>
    constructor
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (hw e x y) (ih y).1
    · calc
        _ ≤ ∑ y ∈ sites, w e x y * C^es.length :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y).2 (hw e x y)
        _ = (∑ y ∈ sites, w e x y) * C^es.length := Finset.sum_mul .. |>.symm
        _ ≤ C*C^es.length := mul_le_mul_of_nonneg_right (rows e x) (pow_nonneg hC _)
        _ = _ := by simp [pow_succ, mul_comm]

/-- Constant row sums give the exact pinned path sum even for repeated sites. -/
theorem constant_rows (sites : Finset X) (w : K → X → X → ℝ) (C : ℝ)
    (rows : ∀ e x, ∑ y ∈ sites, w e x y = C) (es : List K) (x : X) :
    path sites w es x = C^es.length := by
  induction es generalizing x with
  | nil => simp [path]
  | cons e es ih =>
    simp only [path, ih, ← Finset.sum_mul, rows, List.length_cons, pow_succ]
    exact mul_comm _ _

/-- On a finite additive lattice, translation of a difference kernel preserves
its row sum and gives the exact anchored absolute majorant when nonnegative. -/
theorem translated_path [Fintype X] [AddGroup X] (kernel : X → ℝ) (es : List K) (x : X) :
    path Finset.univ (fun _ x y => kernel (y-x)) es x = (∑ z, kernel z)^es.length := by
  apply constant_rows
  intro e z
  exact Fintype.sum_equiv (Equiv.subRight z) _ _ fun _ => rfl

/-- Nonnegative, heterogeneous kernels need only share a row bound. Cost
is one independent site count for every path and one row bound per edge. -/
theorem forest_bound (sites : Finset X) (w : K → X → X → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ e x y, 0 ≤ w e x y)
    (rows : ∀ e x, ∑ y ∈ sites, w e x y ≤ C) (parts : List (List K)) :
    forest sites w parts ≤ (sites.card : ℝ)^parts.length * C^(edges parts) := by
  induction parts with
  | nil => simp [forest, edges]
  | cons es rest ih =>
    have hpath := path_bounds sites w C hC hw rows es
    have hroot : (∑ x ∈ sites, path sites w es x) ≤ sites.card*C^es.length := by
      calc
        _ ≤ ∑ _x ∈ sites, C^es.length := Finset.sum_le_sum fun x _ => (hpath x).2
        _ = _ := by simp
    calc
      _ ≤ (∑ x ∈ sites, path sites w es x) * ((sites.card:ℝ)^rest.length * C^(edges rest)) :=
        mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun x _ => (hpath x).1)
      _ ≤ (sites.card*C^es.length)*((sites.card:ℝ)^rest.length * C^(edges rest)) :=
        mul_le_mul_of_nonneg_right hroot (by positivity)
      _ = _ := by simp only [List.length_cons, edges, pow_succ, pow_add]; ring

/-- A cycle with one designated cut and arbitrarily many further cuts has
exactly one independent root per cut. This also covers a single vertex
and the mask with every edge deleted. -/
theorem cycle_cut_bound (sites : Finset X) (w : K → X → X → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ e x y, 0 ≤ w e x y)
    (rows : ∀ e x, ∑ y ∈ sites, w e x y ≤ C) (mask : List (Option K)) :
    jointForest sites w (split [] mask) ≤
      (sites.card : ℝ)^(mask.countP Option.isNone + 1) *
        C^((mask.length+1) - (mask.countP Option.isNone+1)) := by
  obtain ⟨hlen, hcount⟩ := cut_counts ([] : List K) mask
  simp only [List.length_nil, Nat.zero_add] at hcount
  have hedge : edges (split [] mask) = (mask.length+1)-(mask.countP Option.isNone+1) := by omega
  rw [factor_components]
  simpa only [hlen, hedge] using forest_bound sites w C hC hw rows (split [] mask)

/-- In a cycle with r vertices and s cuts, the root volume, retained-edge
row prices and deleted-edge errors exactly cancel the smearing power. -/
theorem smear_power (a : ℝ) (ha : 0 < a) (r s : ℕ) (hs : s ≤ r) :
    a^r * ((a^4)⁻¹)^s * (a⁻¹)^(r-s) * (a^3)^s = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_sub_cancel_left, pow_add, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
  have h : 4*s = s+3*s := by omega
  rw [h, pow_add]
  field_simp

#print axioms path_terminal
#print axioms factor_components
#print axioms cut_counts
#print axioms path_bounds
#print axioms constant_rows
#print axioms translated_path
#print axioms forest_bound
#print axioms cycle_cut_bound
#print axioms smear_power
end D10.ScalarForest
