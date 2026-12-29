import XuGap.Sprint03Signed

/-! Avoid the loss from replacing the principal mass by a paired envelope.
This module concerns a real component T of the original signed word. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace XuGap.Sprint03

theorem soft_error {e : ℝ} (he : 0 < e) (t z : ℝ) :
    |t| * z ≤ soft e t * z + e * |z| := by
  obtain ⟨_, h, h', _⟩ := soft_bounds he t
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz, ← add_mul]
    exact mul_le_mul_of_nonneg_right h' hz
  exact (mul_le_mul_of_nonpos_right h hz).trans (le_add_of_nonneg_right
    (mul_nonneg he.le (abs_nonneg _)))

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [CompactSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X : Motion μ} {T T₁ ρ ρ₁ ρ₂ L M : Ω → ℝ}

/-- The signed second gauge derivative under the absolute raw word.
No derivative of a phase or division by the word occurs at its zeros. -/
theorem raw_ibp (a : Along X T T₁) (bb : Along X ρ₁ ρ₂) :
    (∫ x, |T x| * ρ₂ x ∂μ) ≤ ∫ x, |T₁ x * ρ₁ x| ∂μ := by
  have lim : Tendsto (fun e : ℝ => (∫ x, |T₁ x * ρ₁ x| ∂μ) + e * ∫ x, |ρ₂ x| ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, |T₁ x * ρ₁ x| ∂μ)) := by
    have hi : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds (x := ∫ x, |T₁ x * ρ₁ x| ∂μ)).add
        (hi.mul (tendsto_const_nhds (x := ∫ x, |ρ₂ x| ∂μ)))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with e he
  have hs := soft_along (show 0 < e from he) a
  have i := compact_L1 μ (hs.val.mul bb.vel)
  have j := compact_L1 μ bb.vel.abs
  have bound : (∫ x, |T x| * ρ₂ x ∂μ) ≤ ∫ x, soft e (T x) * ρ₂ x + e * |ρ₂ x| ∂μ :=
    integral_mono (compact_L1 μ (a.val.abs.mul bb.vel)) (i.add (j.const_mul e))
      (fun x => soft_error he _ _)
  rw [integral_add i (j.const_mul e), integral_const_mul, hs.ibp bb, ← integral_neg] at bound
  refine bound.trans (add_le_add ?_ le_rfl)
  apply integral_mono (compact_L1 μ (hs.vel.mul bb.val).neg)
    (compact_L1 μ (a.vel.mul bb.val).abs)
  intro x
  change -(slope₁ e (T x) * T₁ x * ρ₁ x) ≤ |T₁ x * ρ₁ x|
  rw [mul_assoc]
  exact (neg_le_abs _).trans (slope_abs he _ _)

/-- Energy of the actual score under |T|ρ. The first term on the right
can be estimated by the paired force theorem applied to inserted words. -/
theorem raw_energy (a : Along X T T₁) (bb : Along X ρ₁ ρ₂)
    (h₂ : ∀ x, ρ₂ x = ρ x * (L x ^ 2 + M x))
    (hm : Integrable (fun x => |T x| * ρ x * M x) μ) :
    Integrable (fun x => |T x| * ρ x * L x ^ 2) μ ∧
    (∫ x, |T x| * ρ x * L x ^ 2 ∂μ) ≤
      (∫ x, |T₁ x * ρ₁ x| ∂μ) + ∫ x, |(|T x| * ρ x * M x)| ∂μ := by
  have he : (fun x => |T x| * ρ x * L x ^ 2) =
      (fun x => |T x| * ρ₂ x - |T x| * ρ x * M x) := by
    funext x
    rw [h₂]
    ring
  have i := compact_L1 μ (a.val.abs.mul bb.vel)
  rw [he, integral_sub i hm]
  refine ⟨i.sub hm, ?_⟩
  rw [sub_eq_add_neg, ← integral_neg]
  exact add_le_add (raw_ibp a bb) (integral_mono hm.neg hm.abs (fun _ => neg_le_abs _))

/-- Ordered mixed derivative of a product. No commutation of the fields. -/
theorem mixed_product_bound (t tx ty tyx p px py pxy l m h : ℝ) (hp : 0 ≤ p)
    (he : pxy = p * (m * l + h)) :
    |tyx * p + tx * py + (ty * px + t * pxy)| ≤
    |tyx * p| + |tx * py| + |ty * px| + |t| * p * |h| +
      (|t| * p * l ^ 2 + |t| * p * m ^ 2) / 2 := by
  have q : |t * pxy| ≤ |t| * p * |h| + (|t| * p * l ^ 2 + |t| * p * m ^ 2) / 2 := by
    rw [he, ← mul_assoc, abs_mul, abs_mul, abs_of_nonneg hp]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
    rw [abs_mul]
    have hq : |m| * |l| ≤ (l ^ 2 + m ^ 2) / 2 := by
      nlinarith [sq_nonneg (|l| - |m|), sq_abs m, sq_abs l]
    linarith only [mul_le_mul_of_nonneg_left hq (mul_nonneg (abs_nonneg t) hp)]
  linarith only [q, abs_add_le (tyx * p + tx * py) (ty * px + t * pxy),
    abs_add_le (tyx * p) (tx * py), abs_add_le (ty * px) (t * pxy)]

end XuGap.Sprint03
#print axioms XuGap.Sprint03.soft_error
#print axioms XuGap.Sprint03.raw_ibp
#print axioms XuGap.Sprint03.raw_energy
#print axioms XuGap.Sprint03.mixed_product_bound
