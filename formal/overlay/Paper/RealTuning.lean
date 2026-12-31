import Paper.Quarter
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp

/-! # Real tuning on a finite sequence of scales

With the arrays prescribed at the fine end, a change of the real
coupling changes the whole schedule in the same direction. The update
of the schedule is a contraction on the full real box, including
its boundary. See paper/tuning.md for the hypotheses on the map. -/

namespace Paper
open Finset
noncomputable section

/-- Comparison for two input schedules with equal starting arrays.
No step equation for the schedules themselves is assumed here. -/
theorem real_control {k : ℕ} (A : ℕ → ℝ → Prop) (d e r f : ℕ → ℝ)
    (mono : ∀ i, ∀ {s t}, s ≤ t → A i s → A i t)
    (p : ∀ i, 0 < r i) (m : Monotone r)
    (price : ∑ i ∈ range k, f i ≤ 1/4)
    (step : ∀ i < k, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → A (i+1) a → |d (i+1)| ≤ r (i+1)*b →
      A i ((a+b)/4) ∧ |e i| ≤ f i * r (i+1) * (a+b)) (top : A k 0)
    {B : ℝ} (bound : ∀ i ≤ k, |d i| ≤ B) :
    (∀ i ≤ k, A i (B/3/r i)) ∧ (∑ i ∈ range k, |e i|) ≤ B/3 := by
  have h := (abs_nonneg _).trans (bound 0 (Nat.zero_le k))
  have one (i) (hi : i < k) (a : A (i+1) (B/3/r (i+1))) :
      A i (B/3/r i) ∧ |e i| ≤ f i * (4*B/3) := by
    have v := p (i+1)
    have z : |d (i+1)| ≤ r (i+1)*(B/r (i+1)) := by
      rw [mul_div_cancel₀ _ v.ne']
      exact bound _ hi
    obtain ⟨s,t⟩ := step i hi _ _ (by positivity) (by positivity) a z
    constructor
    · refine mono i (le_trans ?_
        (div_le_div_of_nonneg_left (show 0 ≤ B/3 by positivity) (p i) (m (Nat.le_succ _)))) s
      exact le_of_eq (by ring)
    exact t.trans_eq (by field_simp; ring)
  have a (i) (hi : i ≤ k) : A i (B/3/r i) := by
    induction hi using Nat.decreasingInduction with
    | self => exact mono k (div_nonneg (by positivity) (p k).le) top
    | of_succ i u ih => exact (one i u ih).1
  refine ⟨a,(sum_le_sum (fun i t => (one i (mem_range.mp t) (a _ (mem_range.mp t))).2)).trans ?_⟩
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right price (show 0 ≤ 4*B/3 by positivity)).trans_eq (by ring)

theorem variation_between {k : ℕ} (d : ℕ → ℝ) (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
    |d j-d i| ≤ ∑ u ∈ range k, |d (u+1)-d u| := by
  have l (s t : ℕ) (a : s ≤ t) (b : t ≤ k) :
      |d t-d s| ≤ ∑ u ∈ range k, |d (u+1)-d u| := by
    rw [← sum_Ico_sub d a,range_eq_Ico]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (Nat.zero_le s) b)
        (fun _ _ _ => abs_nonneg _))
  rcases le_total i j with e|e
  · exact l i j e hj
  rw [abs_sub_comm]
  exact l j i e hi

/-- If both schedules satisfy the real step equations then a change of
coupling at any one scale has the same sign at every other scale.
The total variation of the difference is at most half its size there. -/
theorem tuning_variation {k : ℕ} (A : ℕ → ℝ → Prop) (d r f : ℕ → ℝ)
    (mono : ∀ i, ∀ {s t}, s ≤ t → A i s → A i t)
    (p : ∀ i, 0 < r i) (m : Monotone r)
    (price : ∑ i ∈ range k, f i ≤ 1/4)
    (step : ∀ i < k, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → A (i+1) a → |d (i+1)| ≤ r (i+1)*b →
      A i ((a+b)/4) ∧ |d (i+1)-d i| ≤ f i * r (i+1) * (a+b)) (top : A k 0) :
    ∀ i ≤ k, (∑ u ∈ range k, |d (u+1)-d u|) ≤ |d i|/2 ∧
      (∀ j ≤ k, A j (|d i|/2/r j)) ∧
      (0 ≤ d i → ∀ j ≤ k, 2*d i/3 ≤ d j ∧ d j ≤ 3*d i/2) := by
  obtain ⟨v,t,z⟩ := exists_max_image (range (k+1)) (fun i => |d i|) (by simp)
  have b (i) (hi : i ≤ k) : |d i| ≤ |d v| := z i (mem_range.mpr (Nat.lt_succ_iff.mpr hi))
  obtain ⟨h,g⟩ := real_control A d _ r f mono p m price step top b
  have u := Nat.lt_succ_iff.mp (mem_range.mp t)
  have compare (i) (hi : i ≤ k) (j) (hj : j ≤ k) :=
    (variation_between d i j hi hj).trans g
  have lower (i) (hi : i ≤ k) : |d v|/3 ≤ |d i|/2 := by
    linarith only [compare i hi v u,abs_sub_abs_le_abs_sub (d v) (d i)]
  intro i hi
  refine ⟨g.trans (lower i hi),fun j hj =>
    mono j (div_le_div_of_nonneg_right (lower i hi) (p j).le) (h j hj),?_⟩
  intro a j hj
  obtain ⟨c,e⟩ := abs_le.mp (compare i hi j hj)
  have w := lower i hi
  rw [abs_of_nonneg a] at w
  have y : 0 ≤ d j := by linarith only [a,c,w]
  have l := lower j hj
  rw [abs_of_nonneg y] at l
  have b' := b i hi
  rw [abs_of_nonneg a] at b'
  constructor <;> linarith only [w,e,l,b']

/-- The fixed point and a uniform error estimate in the original
distance. All iterates starting in the closed set stay there. -/
theorem real_iterates {E : Type} [MetricSpace E] [CompleteSpace E] (T : E → E)
    {s : Set E} (c : IsClosed s) (p : s.Nonempty) (m : Set.MapsTo T s s)
    (l : ∀ x ∈ s, ∀ y ∈ s, dist (T x) (T y) ≤ dist x y / 3) :
    ∃ b ∈ s, T b = b ∧ (∀ x ∈ s, T x = x → x = b) ∧
      ∀ x ∈ s, ∀ n : ℕ, T^[n] x ∈ s ∧
        dist (T^[n] x) b ≤ (1/3:ℝ)^n * dist x b := by
  let K : NNReal := ⟨1/3,by norm_num⟩
  have t : ContractingWith K (m.restrict T s s) := by
    refine ⟨show (1:ℝ)/3 < 1 by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (T x.val) (T y.val) ≤ (1:ℝ)/3 * dist x.val y.val
    exact (l _ x.property _ y.property).trans_eq (by ring)
  obtain ⟨x,hx⟩ := p
  obtain ⟨b,hb,q,_,_⟩ := t.exists_fixedPoint' c.isComplete m hx (edist_ne_top _ _)
  change T b = b at q
  refine ⟨b,hb,q,fun y hy e => ?_,fun y hy n => ?_⟩
  · have h := l y hy b hb
    rw [q,e] at h
    exact dist_le_zero.mp (by linarith)
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    refine ⟨m ih.1,?_⟩
    have a := l _ ih.1 _ hb
    rw [q] at a
    rw [mul_assoc]
    linarith only [a,ih.2]

/-- The cumulative update is a contraction in the ordinary maximum
distance. Its box is centered on the quadratic schedule. -/
theorem real_box {k : ℕ} (pilot r : ℕ → ℝ)
    (fee : (Fin (k+1) → ℝ) → ℕ → ℝ)
    (p : ∀ i, 0 < r i) (m : Monotone r) {z : ℝ} (hz : |z| ≤ r 0) :
    let s := {x : Fin (k+1) → ℝ | ∀ i, |x i-pilot i| ≤ r i}
    let T := fun x (i : Fin (k+1)) => pilot i + z + ∑ j ∈ range i.val, fee x j
    (∀ x ∈ s, ∀ i < k, 4*|fee x i| ≤ r (i+1)-r i) →
    (∀ x ∈ s, ∀ y ∈ s, ∑ j ∈ range k, |fee x j-fee y j| ≤ dist x y/3) →
    ∃ b ∈ s, T b = b ∧ (∀ x ∈ s, T x = x → x = b) ∧
      ∀ x ∈ s, ∀ n : ℕ, T^[n] x ∈ s ∧
        dist (T^[n] x) b ≤ (1/3:ℝ)^n * dist x b := by
  intro s T h l
  have c : IsClosed s := by
    unfold s
    rw [← Set.iInter_setOf]
    exact isClosed_iInter fun i =>
      isClosed_le ((continuous_apply i).sub continuous_const).abs continuous_const
  have v : s.Nonempty := ⟨(fun i => pilot i),fun i => by simpa using (p i.val).le⟩
  apply real_iterates T c v
  · intro x hx i
    have u := Nat.lt_succ_iff.mp i.isLt
    have b : 4*|∑ j ∈ range i.val, fee x j| ≤ r i-r 0 := by
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
      rw [mul_sum,← sum_range_sub r i.val]
      exact sum_le_sum fun j hj => h x hx j ((mem_range.mp hj).trans_le u)
    unfold T
    rw [show pilot i.val + z + (∑ j ∈ range i.val, fee x j) - pilot i.val =
      z + ∑ j ∈ range i.val, fee x j by ring]
    exact (abs_add_le ..).trans (by linarith only [hz,b,m (Nat.zero_le i.val)])
  intro x hx y hy
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  rw [Real.dist_eq]
  unfold T
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (l x hx y hy))
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.lt_succ_iff.mp i.isLt))
    (fun _ _ _ => abs_nonneg _)

/-- Solve the finite real coupling equations by iteration from any
point of the box. Only the real estimates on the two output arrays
and the scalar correction occur. The constant is independent of k. -/
theorem real_tuning {k : ℕ} (pilot r f : ℕ → ℝ)
    (fee : (Fin (k+1) → ℝ) → ℕ → ℝ)
    (A : (Fin (k+1) → ℝ) → (Fin (k+1) → ℝ) → ℕ → ℝ → Prop)
    (p : ∀ i, 0 < r i) (m : Monotone r)
    (price : ∑ i ∈ range k, f i ≤ 1/4) {z : ℝ} (hz : |z| ≤ r 0) :
    let s := {x : Fin (k+1) → ℝ | ∀ i, |x i-pilot i| ≤ r i}
    let T := fun x (i : Fin (k+1)) => pilot i + z + ∑ j ∈ range i.val, fee x j
    (∀ x ∈ s, ∀ i < k, 4*|fee x i| ≤ r (i+1)-r i) →
    (∀ x ∈ s, ∀ y ∈ s, ∀ i, ∀ {a b}, a ≤ b → A x y i a → A x y i b) →
    (∀ x ∈ s, ∀ y ∈ s, A x y k 0) →
    (∀ x ∈ s, ∀ y ∈ s, ∀ i, ∀ h : i < k, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      A x y (i+1) a → |x ⟨i+1,Nat.succ_lt_succ h⟩-y ⟨i+1,Nat.succ_lt_succ h⟩| ≤ r (i+1)*b →
      A x y i ((a+b)/4) ∧ |fee x i-fee y i| ≤ f i * r (i+1) * (a+b)) →
    ∃ b ∈ s, T b = b ∧ (∀ x ∈ s, T x = x → x = b) ∧
      ∀ x ∈ s, ∀ n : ℕ, T^[n] x ∈ s ∧
        dist (T^[n] x) b ≤ (1/3:ℝ)^n * dist x b := by
  intro s T cost mono top step
  apply real_box pilot r fee p m hz cost
  intro x hx y hy
  let v := fun i => (⟨min i k,Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (k+1))
  let d := fun i => x (v i)-y (v i)
  have bound (i) (_ : i ≤ k) : |d i| ≤ dist x y := by
    unfold d
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y _
  have one (i) (hi : i < k) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (e : A x y (i+1) a) (l : |d (i+1)| ≤ r (i+1)*b) :
      A x y i ((a+b)/4) ∧ |fee x i-fee y i| ≤ f i * r (i+1) * (a+b) := by
    apply step x hx y hy i hi a b ha hb e
    have g : v (i+1) = ⟨i+1,Nat.succ_lt_succ hi⟩ := Fin.ext (min_eq_left hi)
    rwa [← g]
  exact (real_control (A x y) d (fun i => fee x i-fee y i) r f (mono x hx y hy)
    p m price one (top x hx y hy) bound).2

end
end Paper
