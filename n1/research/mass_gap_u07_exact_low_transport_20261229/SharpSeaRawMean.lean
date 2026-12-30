import XuGap.SharpSeaFinite
import XuGap.SharpSeaThreshold

/-!
# Separate caps on the two pieces of the same sea integral

The small approximation error is charged only on the successful
piece. All marked heights, including repeats and zero, are covered by
the mass floor on the complement.
-/

noncomputable section
open MeasureTheory XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open XuGap.Measured.Sea XuGap.OriginalMeasure
namespace XuGap.SharpLow

variable {n : ℕ} [NeZero n] {I Ω : Type} [MeasurableSpace Ω]
    (S : Experiment n I Ω) (T : Ω → Fine n →ₗ[ℂ] Fine n)
    {R L K d δ : ℝ} (i j : I)
    (hl : 0 ≤ L) (hd : 0 < d) (hδ : 0 ≤ δ)

include hl hd hδ in
theorem near_cost (ω : Ω) (ha : gaugeDensity S.β (S.D.link ω) ≠ 0)
    (hi : len (S.r i ω) ≤ R) (hj : len (S.r j ω) ≤ R)
    (ht : ∀ x, ‖T ω x‖ ≤ L * ‖x‖)
    (he : ∀ x, Low (basis (S.D.link ω)) (energy (S.D.link ω)) (d^2) x →
      ‖x-T ω x‖ ≤ δ * ‖x‖) :
    totalChange (substitute S T) i j ω ≤ nearPrice L δ S.m d R := by
  refine actual_price S T i j ω ha (fun H => ?_)
  exact approx_cost (S.D.link ω) ha H S.pos S.small hl hd hδ (T ω) ht he hi hj (S.fine i j)

include hl hd hδ in
theorem near_mean (hk : 0 ≤ K) (ht : ∀ ω x, ‖T ω x‖ ≤ K * ‖x‖)
    (h : (substitute S T).Regular)
    (E : Set Ω) (hE : MeasurableSet E)
    (hu : ∀ᵐ z ∂S.μ, len (S.r i z) ≤ R) (hv : ∀ᵐ z ∂S.μ, len (S.r j z) ≤ R)
    (he : ∀ z ∉ E, gaugeDensity S.β (S.D.link z) ≠ 0 →
      (∀ x, ‖T z x‖ ≤ L * ‖x‖) ∧
      ∀ x, Low (basis (S.D.link z)) (energy (S.D.link z)) (d^2) x →
        ‖x-T z x‖ ≤ δ * ‖x‖) :
    Integrable (totalChange (substitute S T) i j) S.μ ∧
    (∫ z, totalChange (substitute S T) i j z ∂S.μ) ≤
      nearPrice L δ S.m d R + S.μ.real E * (S.m⁻¹ * costScale K R) := by
  letI := S.prob
  have hA : 0 ≤ nearPrice L δ S.m d R := by
    have hm := S.pos
    unfold nearPrice
    positivity
  refine paid_event (μ := S.μ) (f := totalChange (substitute S T) i j)
    hE _ _ (change_meas _ _ _ h) (change_nonneg _ _ _) hA
    (mul_nonneg (inv_nonneg.mpr S.pos.le) (costScale_nonneg _ _)) ?_ le_rfl
  filter_upwards [S.support,hu,hv] with z hz hz₁ hz₂
  refine ⟨fun ho => ?_,fun _ => default_cost S T hk ht i j z hz hz₁ hz₂⟩
  obtain ⟨ht',he'⟩ := he z ho hz
  exact near_cost S T i j hl hd hδ z hz hz₁ hz₂ ht' he'

#print axioms XuGap.SharpLow.near_cost
#print axioms XuGap.SharpLow.near_mean

end XuGap.SharpLow
