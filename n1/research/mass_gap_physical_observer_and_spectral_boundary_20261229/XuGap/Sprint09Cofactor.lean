import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite displacement of the actual Majorana quartet product.
The geometric input to this file is only the first-quadrant unit circle.
The Pfaffian factorization and its physical scope are recorded in README.md.
-/
namespace XuGap.Sprint09
noncomputable section
open Finset

variable {ι : Type*} [DecidableEq ι]

/-- A height and its complementary height, with each quartet repeated in full. -/
structure Spectrum (ι : Type*) where
  c : ι → ℝ
  s : ι → ℝ
  hc : ∀ i, 0 ≤ c i
  hs : ∀ i, 0 ≤ s i
  circle : ∀ i, c i ^ 2 + s i ^ 2 = 1

/-- Oriented product bound. Every spectator on the right is evaluated at x. -/
theorem product_loss (S : Finset ι) (x y r : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hr : ∀ i, 0 ≤ r i) (hl : ∀ i, x i - y i ≤ r i) :
    (∏ i ∈ S, x i) - (∏ i ∈ S, y i) ≤
      ∑ i ∈ S, r i * ∏ k ∈ S.erase i, x k := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi, erase_insert hi]
    have heq : (∑ j ∈ S, r j * ∏ k ∈ (insert i S).erase j, x k) =
        x i * ∑ j ∈ S, r j * ∏ k ∈ S.erase j, x k := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hne : i ≠ j := by rintro rfl; exact hi hj
      rw [erase_insert_of_ne hne, prod_insert (fun h => hi (mem_of_mem_erase h))]
      ring
    rw [heq]
    have px := prod_nonneg (s := S) (fun k _ => hx k)
    have py := prod_nonneg (s := S) (fun k _ => hy k)
    have ht : 0 ≤ ∑ j ∈ S, r j * ∏ k ∈ S.erase j, x k :=
      sum_nonneg fun j _ => mul_nonneg (hr j) (prod_nonneg fun k _ => hx k)
    rcases le_total (x i) (y i) with h | h
    · nlinarith only [mul_le_mul_of_nonneg_left ih (hx i),
        mul_le_mul_of_nonneg_right h py, mul_nonneg (hr i) px]
    · have h1 := mul_le_mul_of_nonneg_right (hl i) px
      have h2 := mul_le_mul_of_nonneg_left ih (hy i)
      have h3 := mul_le_mul_of_nonneg_right h ht
      linarith only [h1, h2, h3]

/-- Euclidean displacement on the quarter circle, without angles or inverses. -/
def chord (x y : Spectrum ι) (i : ι) : ℝ :=
  Real.sqrt ((x.c i - y.c i)^2 + (x.s i - y.s i)^2)

omit [DecidableEq ι] in
theorem chord_sq (x y : Spectrum ι) (i : ι) :
    chord x y i ^ 2 = (x.c i - y.c i)^2 + (x.s i - y.s i)^2 :=
  Real.sq_sqrt (by positivity)

theorem coordinate_loss {u v p q d : ℝ} (hv : 0 ≤ v) (hd : 0 ≤ d)
    (huv : u^2 + v^2 = 1) (hpq : p^2 + q^2 = 1)
    (hd2 : d^2 = (u-p)^2 + (v-q)^2) :
    u - p ≤ d^2 / 2 * u + d * v := by
  have ht : (u*q-v*p)^2 + (1-u*p-v*q)^2 = d^2 := by
    rw [hd2]
    linarith only [huv, hpq, congrArg (fun z : ℝ => z * (p^2+q^2)) huv]
  have h : u*q-v*p ≤ d := by nlinarith only [hd, ht, sq_nonneg (1-u*p-v*q)]
  have he : u - p = d^2 / 2 * u + (u*q-v*p) * v := by
    rw [hd2]
    linarith only [congrArg (fun z : ℝ => z * u) huv,
      congrArg (fun z : ℝ => z * u) hpq, congrArg (fun z : ℝ => z * p) huv]
  rw [he]
  exact add_le_add_left (mul_le_mul_of_nonneg_right h hv) _

variable [Fintype ι]

def factor (x : Spectrum ι) (j k : ι) : ℝ := if k = j then x.s k else x.c k
def alternate (x : Spectrum ι) (j k : ι) : ℝ := if k = j then x.c k else x.s k

def vacuum (x : Spectrum ι) : ℝ := ∏ i, x.c i
def mark (x : Spectrum ι) (j : ι) : ℝ := ∏ k, factor x j k
def flipMark (x : Spectrum ι) (j k : ι) : ℝ :=
  alternate x j k * ∏ i ∈ univ.erase k, factor x j i

theorem mark_eq (x : Spectrum ι) (j : ι) :
    mark x j = x.s j * ∏ k ∈ univ.erase j, x.c k := by
  unfold mark
  rw [← mul_prod_erase univ (factor x j) (mem_univ j)]
  simp only [factor, if_true]
  exact congrArg (x.s j * ·) (prod_congr rfl fun _ h => if_neg (mem_erase.mp h).1)

theorem flip_self (x : Spectrum ι) (j : ι) : flipMark x j j = vacuum x := by
  unfold flipMark vacuum
  rw [← mul_prod_erase univ x.c (mem_univ j)]
  simp only [alternate, factor, if_true]
  exact congrArg (x.c j * ·) (prod_congr rfl fun _ h => if_neg (mem_erase.mp h).1)

theorem flip_other (x : Spectrum ι) (j k : ι) (hne : k ≠ j) :
    flipMark x j k = x.s k * x.s j * ∏ i ∈ (univ.erase k).erase j, x.c i := by
  have hj : j ∈ (univ : Finset ι).erase k := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
  unfold flipMark
  rw [← mul_prod_erase _ (factor x j) hj, ← mul_assoc]
  simp only [alternate, factor, if_neg hne, if_true]
  exact congrArg (x.s k * x.s j * ·) (prod_congr rfl fun _ h => if_neg (mem_erase.mp h).1)

omit [Fintype ι] in
theorem factor_nonneg (x : Spectrum ι) (j k : ι) : 0 ≤ factor x j k := by
  unfold factor
  split
  · exact x.hs _
  · exact x.hc _

theorem mark_nonneg (x : Spectrum ι) (j : ι) : 0 ≤ mark x j :=
  prod_nonneg fun i _ => factor_nonneg x j i

def energy (x y : Spectrum ι) : ℝ := ∑ i, chord x y i ^ 2
def response (x y : Spectrum ι) (j : ι) : ℝ := ∑ k, chord x y k * flipMark x j k

theorem mark_loss (x y : Spectrum ι) (j : ι) :
    mark x j - mark y j ≤ energy x y / 2 * mark x j + response x y j := by
  let r := fun k => chord x y k ^ 2 / 2 * factor x j k + chord x y k * alternate x j k
  have hn : ∀ k, 0 ≤ r k := by
    intro k
    have hf := factor_nonneg x j k
    have ha : 0 ≤ alternate x j k := by
      unfold alternate
      split
      · exact x.hc _
      · exact x.hs _
    have hd : 0 ≤ chord x y k := Real.sqrt_nonneg _
    unfold r
    positivity
  have hl : ∀ k, factor x j k - factor y j k ≤ r k := by
    intro k
    have hd : 0 ≤ chord x y k := Real.sqrt_nonneg _
    by_cases h : k = j
    · simp only [r, factor, alternate, if_pos h]
      exact coordinate_loss (q := y.c k) (x.hc k) hd (by linarith [x.circle k])
        (by linarith [y.circle k]) (by rw [chord_sq, add_comm])
    · simp only [r, factor, alternate, if_neg h]
      exact coordinate_loss (x.hs k) hd (x.circle k) (y.circle k) (chord_sq x y k)
  refine (product_loss univ _ _ r (factor_nonneg x j) (factor_nonneg y j) hn hl).trans_eq ?_
  unfold energy response
  rw [div_eq_mul_inv, sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  unfold r flipMark mark
  rw [← mul_prod_erase univ (factor x j) (mem_univ k)]
  ring

/-- Gauge/collar square roots a,b are included before differencing. -/
theorem weighted_loss {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x y : Spectrum ι) (j : ι) :
    a * mark x j - b * mark y j ≤
      energy x y / 2 * (a * mark x j) +
        (|a-b| * mark x j + a * response x y j) := by
  have h := mark_loss x y j
  have hx := mark_nonneg x j
  have hy := mark_nonneg y j
  have hr : 0 ≤ energy x y / 2 * mark x j + response x y j := by
    have he : 0 ≤ energy x y := sum_nonneg fun _ _ => sq_nonneg _
    have hr : 0 ≤ response x y j := by
      apply sum_nonneg
      intro i _
      have hp : 0 ≤ alternate x j i := by
        unfold alternate
        split
        · exact x.hc _
        · exact x.hs _
      exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hp
        (prod_nonneg fun k _ => factor_nonneg x j k))
    positivity
  rcases le_total a b with hab | hab
  · linarith only [mul_le_mul_of_nonneg_left h ha, mul_le_mul_of_nonneg_right hab hy,
      mul_nonneg (abs_nonneg (a-b)) hx]
  · linarith only [mul_le_mul_of_nonneg_left h hb, mul_le_mul_of_nonneg_right hab hr,
      mul_le_mul_of_nonneg_right (le_abs_self (a-b)) hx]

/-- A one-endpoint error computed on the original quartet coefficients. -/
def error (a b : ℝ) (x y : Spectrum ι) (j : ι) : ℝ :=
  2 * energy x y * (a * mark x j)^2 +
    8 * (a-b)^2 * mark x j ^ 2 + 8 * a^2 * response x y j ^ 2

theorem scalar_square {A B E p q : ℝ} (ha : 0 ≤ A)
    (h : A - B ≤ E / 2 * A + (p + q)) :
    A^2 ≤ 2 * B^2 + (2 * E * A^2 + 8 * p^2 + 8 * q^2) := by
  linarith only [mul_le_mul_of_nonneg_left h ha, sq_nonneg (A-B),
    sq_nonneg (A-2*(p+q)), sq_nonneg (p-q)]

theorem weighted_square {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x y : Spectrum ι) (j : ι) :
    (a * mark x j)^2 ≤ 2 * (b * mark y j)^2 + error a b x y j := by
  have h := scalar_square (mul_nonneg ha (mark_nonneg x j)) (weighted_loss ha hb x y j)
  unfold error
  simpa only [mul_pow, sq_abs, mul_assoc, mul_left_comm, mul_comm, add_assoc] using h

/-- Two-sided L1 difference, retaining the signed choice of the larger endpoint
inside the maximum. No derivative or intermediate configuration is required. -/
def cost (a b : ℝ) (x y : Spectrum ι) (j : ι) : ℝ :=
  2 * (a * mark x j) * (energy x y / 2 * (a * mark x j) +
    (|a-b| * mark x j + a * response x y j))

theorem cofactor_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x y : Spectrum ι) (j : ι) :
    |(a * mark x j)^2 - (b * mark y j)^2| ≤
      max (cost a b x y j) (cost b a y x j) := by
  apply abs_le.mpr
  constructor
  · have h := mul_le_mul_of_nonneg_left (weighted_loss hb ha y x j)
      (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (mul_nonneg hb (mark_nonneg y j)))
    have hm := le_max_right (cost a b x y j) (cost b a y x j)
    unfold cost at hm ⊢
    linarith only [h, hm, sq_nonneg (a * mark x j - b * mark y j)]
  · have h := mul_le_mul_of_nonneg_left (weighted_loss ha hb x y j)
      (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (mul_nonneg ha (mark_nonneg x j)))
    have hm := le_max_left (cost a b x y j) (cost b a y x j)
    unfold cost at hm ⊢
    linarith only [h, hm, sq_nonneg (a * mark x j - b * mark y j)]

def pairs (x : Spectrum ι) (j : ι) : ℝ :=
  ∑ k ∈ univ.erase j, flipMark x j k ^ 2

theorem response_sq (x y : Spectrum ι) (j : ι) :
    response x y j ^ 2 ≤
      2 * chord x y j ^ 2 * vacuum x ^ 2 + 2 * energy x y * pairs x j := by
  let S := (univ : Finset ι).erase j
  have hs := sum_mul_sq_le_sq_mul_sq S (chord x y) (flipMark x j)
  have he : ∑ k ∈ S, chord x y k ^ 2 ≤ energy x y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)
  have hp := mul_le_mul_of_nonneg_right he
    (show 0 ≤ ∑ k ∈ S, flipMark x j k ^ 2 from sum_nonneg fun _ _ => sq_nonneg _)
  unfold response pairs
  rw [← add_sum_erase univ _ (mem_univ j), flip_self]
  change (chord x y j * vacuum x + ∑ k ∈ S, chord x y k * flipMark x j k)^2 ≤
    2 * chord x y j ^ 2 * vacuum x ^ 2 + 2 * energy x y * ∑ k ∈ S, flipMark x j k ^ 2
  linarith only [hs, hp,
    sq_nonneg (chord x y j * vacuum x - ∑ k ∈ S, chord x y k * flipMark x j k)]

/-- Diagonal summation costs just one vacuum term, even on a large selected set. -/
theorem response_sum (x y : Spectrum ι) (J : Finset ι) :
    (∑ j ∈ J, response x y j ^ 2) ≤
      2 * energy x y * (vacuum x ^ 2 + ∑ j ∈ J, pairs x j) := by
  have he : ∑ k ∈ J, chord x y k ^ 2 ≤ energy x y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun _ _ _ => sq_nonneg _)
  refine (sum_le_sum fun j _ => response_sq x y j).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (vacuum x))]

def selected (J : Finset ι) (a : ℝ) (x : Spectrum ι) : ℝ :=
  ∑ j ∈ J, (a * mark x j)^2

def budget (J : Finset ι) (a b : ℝ) (x y : Spectrum ι) : ℝ :=
  2 * energy x y * selected J a x + 8 * (a-b)^2 * (∑ j ∈ J, mark x j ^ 2) +
    16 * a^2 * energy x y * (vacuum x ^ 2 + ∑ j ∈ J, pairs x j)

/-- A finite displacement bound for an arbitrary sharp set of labels.
Use the same labels on the right, even when y has different heights. -/
theorem selected_transport (J : Finset ι) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x y : Spectrum ι) :
    selected J a x ≤ 2 * selected J b y + budget J a b x y := by
  unfold selected budget
  unfold selected
  refine (sum_le_sum fun j (_ : j ∈ J) => weighted_square ha hb x y j).trans ?_
  unfold error
  simp only [sum_add_distrib, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (response_sum x y J) (sq_nonneg a)]

/-- Coefficient of one chosen mass pair. All products use the same spectrum. -/
theorem mass_pair (x : Spectrum ι) (j : ι) :
    mark x j ^ 2 = (1 - x.c j ^ 2) * ∏ i ∈ univ.erase j, x.c i ^ 2 := by
  rw [mark_eq, mul_pow, prod_pow]
  rw [show x.s j ^ 2 = 1 - x.c j ^ 2 by linarith [x.circle j]]

/-- On a regular field this is exactly p₀ times a single squared R eigenvalue.
Only the marked height has to be nonzero for the equality. -/
theorem trace_mark (x : Spectrum ι) (j : ι) (hj : x.c j ≠ 0) (q : ℝ) :
    vacuum x ^ 2 * (q * x.s j / x.c j)^2 = (q * mark x j)^2 := by
  rw [mark_eq]
  unfold vacuum
  rw [← mul_prod_erase univ x.c (mem_univ j), ← mul_pow]
  congr 1
  rw [← mul_div_assoc, div_eq_iff hj]
  ring

end
end XuGap.Sprint09

#print axioms XuGap.Sprint09.product_loss
#print axioms XuGap.Sprint09.chord_sq
#print axioms XuGap.Sprint09.coordinate_loss
#print axioms XuGap.Sprint09.mark_eq
#print axioms XuGap.Sprint09.flip_self
#print axioms XuGap.Sprint09.flip_other
#print axioms XuGap.Sprint09.factor_nonneg
#print axioms XuGap.Sprint09.mark_nonneg
#print axioms XuGap.Sprint09.mark_loss
#print axioms XuGap.Sprint09.weighted_loss
#print axioms XuGap.Sprint09.scalar_square
#print axioms XuGap.Sprint09.weighted_square
#print axioms XuGap.Sprint09.cofactor_abs
#print axioms XuGap.Sprint09.response_sq
#print axioms XuGap.Sprint09.response_sum
#print axioms XuGap.Sprint09.selected_transport
#print axioms XuGap.Sprint09.mass_pair
#print axioms XuGap.Sprint09.trace_mark
