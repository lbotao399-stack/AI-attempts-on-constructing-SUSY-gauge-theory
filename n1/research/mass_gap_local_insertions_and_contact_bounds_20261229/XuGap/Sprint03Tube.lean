import XuGap.Sprint03Normal
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Quadratic small tubes. The lower bound on the real part w is needed
only on the support of the marked density, as for the original collar. -/
noncomputable section
open MeasureTheory
namespace XuGap.Sprint03

theorem cap_floor {G w u v s : ℝ} (hs : 0 < s) (hp : 0 ≤ G)
    (hw : 0 < G → 1 / 2 ≤ w) (hu : |u| ≤ s) (hv : |v| ≤ s) :
    G ≤ 64 * (G * w ^ 4 * bump s u * bump s v) := by
  rcases hp.eq_or_lt with h|h
  · rw [← h]; simp
  have hl := pow_le_pow_left₀ (by norm_num) (hw h) 4
  have hm := mul_le_mul_of_nonneg_left hl hp
  have ht := mul_le_mul hm (bump_floor hs hu) (by norm_num) (by positivity)
  have hb := (show 0 ≤ (1 : ℝ) / 2 by norm_num).trans (bump_floor hs hu)
  have hr := mul_le_mul ht (bump_floor hs hv) (by norm_num) (by positivity)
  linarith

theorem mixed_abs {w u v G D E K : ℝ} (hw : |w| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |mixed w u v G D E K| ≤ |K| + 2 * |D| + 3 * |G| + 3 * |E| := by
  have aux {x y z c : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hc : 0 ≤ c) :
      |c * x * y * z| ≤ c * |z| := by
    simp only [abs_mul, abs_of_nonneg hc]
    have p := mul_le_mul_of_nonneg_left hx hc
    rw [mul_one] at p
    have q := mul_le_mul p hy (abs_nonneg _) hc
    rw [mul_one] at q
    exact mul_le_mul_of_nonneg_right q (abs_nonneg _)
  unfold mixed
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add ?_ (aux hv hw (by norm_num))))
      (aux hu hv (by norm_num)))) (aux hu hw (by norm_num)))
  simpa only [one_mul, sq] using aux (z := K) hw hw (show (0 : ℝ) ≤ 1 by norm_num)

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [CompactSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X Y : Motion μ} {G D E K u v w r : Ω → ℝ}

/-- An endpoint estimate in terms of ordinary first and mixed derivatives.
r may dominate the two tested normal coordinates, e.g. a rank-three radius. -/
theorem tube
    (a : Along X G D) (b : Along Y G E) (k : Along Y D K)
    (xu : Along X u w) (xw : Along X w (fun x => -u x))
    (yv : Along Y v w) (yw : Along Y w (fun x => -v x))
    (fixv : ∀ t x, v (X.act t x) = v x) (fixu : ∀ t x, u (Y.act t x) = u x)
    (hp : ∀ x, 0 ≤ G x) (hw : ∀ x, 0 < G x → 1 / 2 ≤ w x)
    (unit : ∀ x, |w x| ≤ 1 ∧ |u x| ≤ 1 ∧ |v x| ≤ 1)
    (hr : Measurable r) (proj : ∀ x, |u x| ≤ r x ∧ |v x| ≤ r x)
    {s : ℝ} (hs : 0 < s) :
    (∫ x in {x | r x ≤ s}, G x ∂μ) ≤
      (64 * (Real.pi / 2) ^ 2 * (∫ x, |K x| + 2 * |D x| + 3 * |G x| + 3 * |E x| ∂μ)) * s ^ 2 := by
  let B := fun x => G x * w x ^ 4 * bump s (u x) * bump s (v x)
  let M := fun x => mixed (w x) (u x) (v x) (G x) (D x) (E x) (K x)
  let R := fun x => |K x| + 2 * |D x| + 3 * |G x| + 3 * |E x|
  have hB : Continuous B := ((a.val.mul (xw.val.pow 4)).mul
    ((bump_cont s).comp xu.val)).mul ((bump_cont s).comp yv.val)
  have hR : Continuous R := ((k.vel.abs.add (continuous_const.mul a.vel.abs)).add
    (continuous_const.mul a.val.abs)).add (continuous_const.mul b.vel.abs)
  have hM : Continuous M := by
    unfold M mixed
    exact (((((xw.val.pow 2).mul k.vel).sub
      (((continuous_const.mul yv.val).mul xw.val).mul a.vel)).add
      (((continuous_const.mul xu.val).mul yv.val).mul a.val)).sub
      (((continuous_const.mul xu.val).mul xw.val).mul b.vel))
  have hc := continuous_iff_continuousAt.mpr (fun z => (cut_deriv hs z).continuousAt)
  have hmc := (hM.mul (hc.comp xu.val)).mul (hc.comp yv.val)
  have ht : MeasurableSet {x | r x ≤ s} := measurableSet_le hr measurable_const
  have hfirst : (∫ x in {x | r x ≤ s}, G x ∂μ) ≤ 64 * ∫ x, B x ∂μ := by
    rw [← integral_indicator ht, ← integral_const_mul]
    apply integral_mono ((compact_L1 μ a.val).indicator ht) ((compact_L1 μ hB).const_mul _)
    intro x
    change ({x | r x ≤ s} : Set Ω).indicator G x ≤ 64 * B x
    by_cases hx : x ∈ {x | r x ≤ s}
    · rw [Set.indicator_of_mem hx]
      exact cap_floor hs (hp x) (hw x) ((proj x).1.trans hx) ((proj x).2.trans hx)
    rw [Set.indicator_of_not_mem hx]
    unfold B bump
    have := hp x
    positivity
  have hsecond : (∫ x, B x ∂μ) ≤ (s * (Real.pi / 2)) ^ 2 * ∫ x, R x ∂μ := by
    unfold B
    rw [normal_identity a b k xu xw yv yw fixv fixu hs, ← integral_const_mul]
    apply integral_mono (compact_L1 μ hmc) ((compact_L1 μ hR).const_mul _)
    intro x
    apply le_trans (le_abs_self _)
    change |M x * cut s (u x) * cut s (v x)| ≤ _ * R x
    rw [abs_mul, abs_mul, mul_assoc, sq, mul_comm _ (R x)]
    exact mul_le_mul (mixed_abs (unit x).1 (unit x).2.1 (unit x).2.2)
      (mul_le_mul (cut_bound hs _) (cut_bound hs _) (abs_nonneg _) (by positivity))
      (by positivity) (by unfold R; positivity)
  refine hfirst.trans ((mul_le_mul_of_nonneg_left hsecond (by norm_num : (0 : ℝ) ≤ 64)).trans ?_)
  unfold R
  exact le_of_eq (by ring)

end XuGap.Sprint03
#print axioms XuGap.Sprint03.cap_floor
#print axioms XuGap.Sprint03.mixed_abs
#print axioms XuGap.Sprint03.tube
