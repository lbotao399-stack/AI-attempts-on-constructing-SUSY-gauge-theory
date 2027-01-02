import Su2Network.Order

/-! The fifth-order remainder is summable at the boundary. At radius zero the estimate is exact. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

theorem series_tail {a : ℕ → ℝ} {r t c : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hr : 0 < r) (ht : 0 ≤ t) (hs : t ≤ r)
    (hu : Summable (fun i => a i * r^i)) (hb : (∑' i, a i * r^i) ≤ c) (k : ℕ) :
    Summable (fun j => a (j+k) * t^(j+k)) ∧
    (∑' j, a (j+k) * t^(j+k)) ≤ c * (t/r)^k := by
  have he (i : ℕ) : 0 ≤ a i * r^i := mul_nonneg (ha i) (pow_nonneg hr.le _)
  have hi : Function.Injective (fun j : ℕ => j+k) := fun _ _ h => Nat.add_right_cancel h
  have hg : Summable (fun j => a (j+k) * r^(j+k)) := hu.comp_injective hi
  have hk : (∑' j, a (j+k) * r^(j+k)) ≤ c :=
    (Summable.tsum_le_tsum_of_inj _ hi (fun i _ => he i) (fun _ => le_rfl) hg hu).trans hb
  have hy (j : ℕ) : a (j+k) * t^(j+k) ≤ (a (j+k) * r^(j+k)) * (t/r)^k := by
    rw [mul_assoc,pow_add r,mul_assoc (r^j),div_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ hr.ne'),pow_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hs _) (pow_nonneg ht _)) (ha _)
  have hx := Summable.of_nonneg_of_le
    (fun j => mul_nonneg (ha _) (pow_nonneg ht (j+k))) hy (hg.mul_right _)
  refine ⟨hx,(hx.tsum_le_tsum hy (hg.mul_right _)).trans ?_⟩
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hk (by positivity)

variable {d : Window} {F : Chart n → ℂ} {b c : ℝ}

theorem rooted_tail (E : Expansion d F b c) (a : Label n)
    {t : ℝ} (ht : 0 ≤ t) (hs : t ≤ d.radius) (k : ℕ) :
    Summable (fun j => rootedDegree F (d.rate/2) a (j+k) * t^(j+k)) ∧
    (∑' j, rootedDegree F (d.rate/2) a (j+k) * t^(j+k)) ≤ c * (t/d.radius)^k :=
  series_tail (rooted_nonneg _ _ _) d.radius_pos ht hs
    (rooted_budget E a).1 (rooted_budget E a).2 k

theorem first_four (E : Expansion d F b c) (a : Label n) {t : ℝ}
    (ht : 0 ≤ t) (hs : t ≤ d.radius) :
    (∀ k ∈ Finset.Icc 1 4, rootedDegree F (d.rate/2) a k ≤ c / d.radius^k) ∧
    (∑' j, rootedDegree F (d.rate/2) a (j+5) * t^(j+5)) ≤ c * (t/d.radius)^5 := by
  refine ⟨fun k _ => ?_,(rooted_tail E a ht hs 5).2⟩
  rw [le_div_iff₀ (pow_pos d.radius_pos _)]
  exact ((rooted_budget E a).1.le_tsum k (fun j _ =>
    mul_nonneg (rooted_nonneg _ _ _ _) (pow_nonneg d.radius_pos.le j))).trans (rooted_budget E a).2

end XuGap.Su2Construction.Network
end
