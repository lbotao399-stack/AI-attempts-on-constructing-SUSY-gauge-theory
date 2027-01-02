import MixedSigned
import OrderedSigned
import OddPhysical

/-! # Absolute bilinear correlations with the original time order -/
set_option maxHeartbeats 800000
set_option maxRecDepth 5500
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff Reflection
open scoped SchwartzMap
noncomputable section
variable {N : ℕ+} {j : ℕ} (a : ℝ) (u : Fin j → Bool) (Z : Matrix Field Field ℂ)
    (hZ : ∀ b i j c, Z (.bilinear b) (.strength i j c) = 0)
    {D : ℝ} (hD : 0 ≤ D) (hb : ∀ b c : Bool, ‖Z (.bilinear b) (.bilinear c)‖ ≤ D)
    (f : 𝓢(Fin j → Space,ℂ)) (hf : TimeOrdered f)
    {M : ℝ} (hM : 0 ≤ M) (hF : ∀ y, ‖f y‖ ≤ M) (hj : j ≤ 6*N.val^4)
include hZ hD hb hf hM hF hj

theorem ordered_correlation_bound (β : ℝ) (c : SU2 → ℝ)
    (μ : Measure (GaugeField (N*2))) [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
    (he : ∀ O : GaugeField (N*2) → Grassmann N, expectation β c O =
      baseMoment (opposite N) μ O / (massPartition (opposite N) μ 0 : ℂ)) :
    ‖latticeCorrelation (N:=N) a β c Z (fun i => .bilinear (u i)) f‖ ≤
      |a|^(4*j) * M * (2*D)^j *
        (massCoeff (opposite N) μ j / massPartition (opposite N) μ 0) := by
  classical
  let S := Finset.univ.filter fun x : Fin j → Lattice N => f (fun i => position a (x i)) ≠ 0
  have hx (x : Fin j → Lattice N) (hs : x ∈ S) : f (fun i => position a (x i)) ≠ 0 :=
    (Finset.mem_filter.mp hs).2
  have ht := sigma_ordered (opposite N) μ h hj (fun x => position a x 3) S
    (fun x hs => hf.2 (subset_tsupport _ (hx x hs)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
  unfold latticeCorrelation
  rw [← Finset.sum_subset (Finset.subset_univ S) (by
    intro x hx hn
    have hz : f (fun i => position a (x i)) = 0 := by
      by_contra hu
      exact hn (Finset.mem_filter.mpr ⟨hx,hu⟩)
    rw [hz,mul_zero,zero_mul]),Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hs => ?_)
  rw [he,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_assoc (_ * M)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hF _) (by positivity))
    (mixed_signed_bound _ h x (ordered_sites_injective a x f hf (hx x hs))
      u Z hZ hb) (norm_nonneg _) (by positivity)

theorem smooth_ordered_bound (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) :
    let μ := weightLaw (wilsonFamily N β hc)
    ‖latticeCorrelation (N:=N) a β c Z (fun i => .bilinear (u i)) f‖ ≤
      |a|^(4*j) * M * (2*D)^j *
        (massCoeff (opposite N) μ j / massPartition (opposite N) μ 0) :=
  ordered_correlation_bound a u Z hZ hD hb f hf hM hF hj β c _
    (weightLaw_regular _) (weightLaw_expectation β hc)

theorem sharp_ordered_bound (clip : YM.RG.Clip) (b t : ℝ) (ht : t ≤ 1/2000) :
    let μ := sharpLaw N clip b t
    ‖latticeCorrelation (N:=N) a 0 (actionCutoff t b (flowAction clip)) Z
      (fun i => .bilinear (u i)) f‖ ≤
      |a|^(4*j) * M * (2*D)^j *
        (massCoeff (opposite N) μ j / massPartition (opposite N) μ 0) :=
  ordered_correlation_bound a u Z hZ hD hb f hf hM hF hj 0 _ _
    (sharpLaw_regular N clip b t ht) (sharpLaw_expectation clip b t ht)

end
end Paper.Occupied
