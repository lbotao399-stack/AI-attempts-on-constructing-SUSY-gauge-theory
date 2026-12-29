import XuGap.Sprint03Kato
import XuGap.Sprint03Fisher

/-! From signed density derivatives to tubes and inverse moments on one link. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace XuGap.Sprint03
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [CompactSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X Y : Motion μ} {G D E K U V u v w r : Ω → ℝ}

def jetPrice (μ : Measure Ω) (G D E K U V : Ω → ℝ) : ℝ :=
  (∫ x, |U x| ∂μ) + (∫ x, |V x| ∂μ) + (∫ x, |K x| ∂μ) +
    2 * (∫ x, |D x| ∂μ) + 3 * (∫ x, |G x| ∂μ) + 3 * (∫ x, |E x| ∂μ)

theorem soft_price {e : ℝ} (he : 0 < e) (a : Along X G D) (aa : Along X D U)
    (b : Along Y G E) (bb : Along Y E V) (k : Along Y D K) :
    (∫ x, |bend e (G x) * E x * D x + slope₁ e (G x) * K x| +
       2 * |slope₁ e (G x) * D x| + 3 * |soft e (G x)| +
       3 * |slope₁ e (G x) * E x| ∂μ) ≤ jetPrice μ G D E K U V := by
  have i := compact_L1 μ ((slope_along he b).mul k).vel.abs
  have j := compact_L1 μ (soft_along he a).vel.abs
  have p := compact_L1 μ (soft_along he a).val.abs
  have q := compact_L1 μ (soft_along he b).vel.abs
  have jd := integral_mono j (compact_L1 μ a.vel.abs) (fun x => slope_abs he _ _)
  have qe := integral_mono q (compact_L1 μ b.vel.abs) (fun x => slope_abs he _ _)
  have pg := integral_mono p (compact_L1 μ a.val.abs) (fun x => by
    change |soft e (G x)| ≤ |G x|
    rw [abs_of_nonneg (soft_bounds he _).1]
    exact (soft_bounds he _).2.1)
  have i₂ := Integrable.add (f := fun x => |bend e (G x) * E x * D x +
    slope₁ e (G x) * K x|) (g := fun x => 2 * |slope₁ e (G x) * D x|) i (j.const_mul 2)
  have i₃ : Integrable (fun x => |bend e (G x) * E x * D x + slope₁ e (G x) * K x| +
      2 * |slope₁ e (G x) * D x| + 3 * |soft e (G x)|) μ := i₂.add (p.const_mul 3)
  rw [integral_add i₃ (q.const_mul 3), integral_const_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left qe (by norm_num))
  change (∫ x, |bend e (G x) * E x * D x + slope₁ e (G x) * K x| +
      2 * |slope₁ e (G x) * D x| + 3 * |soft e (G x)| ∂μ) ≤ _
  have i₂' : Integrable (fun x => |bend e (G x) * E x * D x + slope₁ e (G x) * K x| +
      2 * |slope₁ e (G x) * D x|) μ := i₂
  rw [integral_add i₂' (p.const_mul 3), integral_add i (j.const_mul 2),
    integral_const_mul, integral_const_mul]
  exact add_le_add (add_le_add (mixed_defect he a aa b bb k)
    (mul_le_mul_of_nonneg_left jd (by norm_num))) (mul_le_mul_of_nonneg_left pg (by norm_num))

/-- Removing an absolute-value regularization with a uniform error at most e. -/
theorem remove_soft (μ : Measure Ω) [IsFiniteMeasure μ] (c : Continuous G)
    {A : ℝ} (h : ∀ e : ℝ, 0 < e → (∫ x, soft e (G x) ∂μ) ≤ A) :
    (∫ x, |G x| ∂μ) ≤ A := by
  have lim : Tendsto (fun e : ℝ => A + μ.real Set.univ * e) (𝓝[>] 0) (𝓝 A) := by
    have hi : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := A)).add ((tendsto_const_nhds (x := μ.real Set.univ)).mul hi)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with e he
  have cs := (continuous_iff_continuousAt.mpr
    (fun t => (rad_deriv (show 0 < e from he) t).continuousAt)).comp c
  have i : Integrable (fun x => soft e (G x)) μ :=
    compact_L1 μ (cs.sub continuous_const)
  have h' : (∫ x, |G x| ∂μ) ≤ ∫ x, soft e (G x) + e ∂μ :=
    integral_mono (compact_L1 μ c.abs) (i.add (integrable_const _))
      (fun x => (soft_bounds he _).2.2.1)
  rw [integral_add i (integrable_const _), integral_const, smul_eq_mul] at h'
  exact h'.trans (add_le_add (h e he) le_rfl)

theorem signed_tube (a : Along X G D) (aa : Along X D U)
    (b : Along Y G E) (bb : Along Y E V) (k : Along Y D K)
    (xu : Along X u w) (xw : Along X w (fun x => -u x))
    (yv : Along Y v w) (yw : Along Y w (fun x => -v x))
    (fixv : ∀ t x, v (X.act t x) = v x) (fixu : ∀ t x, u (Y.act t x) = u x)
    (hw : ∀ x, G x ≠ 0 → 1 / 2 ≤ w x)
    (unit : ∀ x, |w x| ≤ 1 ∧ |u x| ≤ 1 ∧ |v x| ≤ 1)
    (hr : Measurable r) (proj : ∀ x, |u x| ≤ r x ∧ |v x| ≤ r x)
    (s : ℝ) (hs : 0 < s) :
    (∫ x in {x | r x ≤ s}, |G x| ∂μ) ≤
      (64 * (Real.pi / 2) ^ 2 * jetPrice μ G D E K U V) * s ^ 2 := by
  apply remove_soft _ a.val
  intro e he
  have hw' : ∀ x, 0 < soft e (G x) → 1 / 2 ≤ w x := by
    intro x hx
    apply hw x
    exact abs_pos.mp (hx.trans_le (soft_bounds he _).2.1)
  have ht := tube (soft_along he a) (soft_along he b) ((slope_along he b).mul k)
    xu xw yv yw fixv fixu (fun x => (soft_bounds he _).1) hw' unit hr proj hs
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (soft_price he a aa b bb k) (by positivity)) (sq_nonneg s))

theorem signed_inverse (a : Along X G D) (aa : Along X D U)
    (b : Along Y G E) (bb : Along Y E V) (k : Along Y D K)
    (xu : Along X u w) (xw : Along X w (fun x => -u x))
    (yv : Along Y v w) (yw : Along Y w (fun x => -v x))
    (fixv : ∀ t x, v (X.act t x) = v x) (fixu : ∀ t x, u (Y.act t x) = u x)
    (hw : ∀ x, G x ≠ 0 → 1 / 2 ≤ w x)
    (unit : ∀ x, |w x| ≤ 1 ∧ |u x| ≤ 1 ∧ |v x| ≤ 1)
    (hr : Measurable r) (proj : ∀ x, |u x| ≤ r x ∧ |v x| ≤ r x)
    {R : ℝ} (hR : 0 < R) :
    Integrable (fun x => |G x| / r x) μ ∧
      (∫ x, |G x| / r x ∂μ) ≤
      4 * (64 * (Real.pi / 2) ^ 2 * jetPrice μ G D E K U V) * R + (∫ x, |G x| ∂μ) / R :=
  inverse_L1 (compact_L1 μ a.val.abs) (fun _ => abs_nonneg _) hr
    (fun x => (abs_nonneg _).trans (proj x).1)
    (signed_tube a aa b bb k xu xw yv yw fixv fixu hw unit hr proj) hR

end XuGap.Sprint03
#print axioms XuGap.Sprint03.jetPrice
#print axioms XuGap.Sprint03.soft_price
#print axioms XuGap.Sprint03.remove_soft
#print axioms XuGap.Sprint03.signed_tube
#print axioms XuGap.Sprint03.signed_inverse
