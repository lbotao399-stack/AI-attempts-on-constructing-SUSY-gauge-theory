import XuGap.QuartetBand
import XuGap.RetainedGauge

/-!
# A gauge-weighted band in the actual two finite integrals

No conditioning on a positive vacuum and no measure on singular
configurations is introduced. The full normalization is unchanged.
-/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n] {I : Type} [Fintype I] [DecidableEq I]
    {f : I → BoxSite n → ℝ} {bad : I → Finset I} {B : I → Finset (BoxSite n)}
    {C κ p θ : ℝ} (b : PairBoundary) (β : ℝ)

theorem PairBoundary.band_point (hn : Even n) (hf : TestPartition f)
    (hs : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0) (hb : CoversDiscarded bad B f)
    (hk : 0 ≤ κ) (ht : θ < 1) (hc : C*θ < 1) (hw : 2*(windowBound C κ θ)^2 ≤ 1)
    (U : BoxGauge n) (hu : U ∈ b.quartetBand B C κ p θ) :
    b.faceProduct β U * quartetYield n C κ p θ ≤ b.weighted β (retainedValue bad f) U := by
  obtain ⟨l,D,d,he⟩ := hu
  rw [← b.retained_gauge β hf hs l U,← b.faces_gauge β l U,weighted]
  by_cases hl : b.faceProduct β (gaugeChange l U) = 0
  · rw [hl,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (d.lower (b.charged hl) hn hk ht hc hw he.le hf hs hb)
    (b.gauge_nonneg _ _)

theorem PairBoundary.band_link (hn : Even n) (hf : TestPartition f)
    (hs : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0) (hb : CoversDiscarded bad B f)
    (hk : 0 ≤ κ) (ht : θ < 1) (hc : C*θ < 1) (hw : 2*(windowBound C κ θ)^2 ≤ 1) :
    b.bandWeight β B C κ p θ * quartetYield n C κ p θ ≤
      b.linkIntegral β (retainedValue bad f) := by
  have hi := b.weighted_integrable β (retainedValue_continuous bad f)
  have ha : Integrable (b.faceProduct (n := n) β) (boxHaar n) :=
    (b.faces_continuous β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [bandWeight,← integral_mul_const]
  apply le_trans (setIntegral_mono_on (ha.mul_const _).integrableOn hi.integrableOn
    (b.band_open _ _ _ _ _).measurableSet (b.band_point β hn hf hs hb hk ht hc hw))
  exact setIntegral_le_integral hi (Filter.Eventually.of_forall (b.retained_nonneg β hn hf hs))

theorem PairBoundary.band_bound (hn : Even n) (hf : TestPartition f)
    (hs : ∀ i j, j ∉ bad i → ∀ x, f i x * f j x = 0) (hb : CoversDiscarded bad B f)
    (hk : 0 ≤ κ) (ht : θ < 1) (hc : C*θ < 1) (hw : 2*(windowBound C κ θ)^2 ≤ 1)
    (r p : ℝ) :
    r^2 * (b.bandWeight β B C κ p θ * quartetYield n C κ p θ) / b.partition n β ≤
    outsidePairs bad (fun i j => b.pairMean β (r • f i) (r • f j)) := by
  rw [b.retained_scale]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (b.band_link β hn hf hs hb hk ht hc hw) (sq_nonneg _)) (b.partition_pos hn β).le

end XuGap

#print axioms XuGap.PairBoundary.band_point
#print axioms XuGap.PairBoundary.band_link
#print axioms XuGap.PairBoundary.band_bound
