import XuGap.SharpSeaCosts
import XuGap.SharpSeaExperiment
import XuGap.SharpSeaMean

/-!
# An estimate for each displayed line of the actual measured experiment

Any admissible map can be used in this intermediate lemma. The cap
holds on every history, and one exceptional set serves all positions.
-/

noncomputable section
open MeasureTheory XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure XuGap.Measured.Sea
namespace XuGap.SharpLow

variable {n : ℕ} [NeZero n] {I Ω : Type} [MeasurableSpace Ω]
    (S : Experiment n I Ω) (T : Ω → Fine n →ₗ[ℂ] Fine n)
    {R L d : ℝ} (hl : 0 ≤ L) (ht : ∀ ω x, ‖T ω x‖ ≤ L * ‖x‖)
    (i j : I) (ω : Ω) (ha : gaugeDensity S.β (S.D.link ω) ≠ 0)
    (hi : len (S.r i ω) ≤ R) (hj : len (S.r j ω) ≤ R)

theorem screen_price (H : Heights (square (S.D.link ω)))
    (e : S.showAt ω = S.screen ω H) :
    totalChange S i j ω = ∑ x ∈ H.points, ‖marked (S.D.link ω) H (S.r i ω) (S.r j ω)
      S.m (S.fine i j) x - marked (S.D.link ω) H (S.t i ω) (S.t j ω) S.m (S.fine i j) x‖ := by
  unfold totalChange
  rw [e]
  rfl

include ha in
theorem actual_price {C : ℝ}
    (h : ∀ H : Heights (square (S.D.link ω)),
      ∑ x ∈ H.points, ‖marked (S.D.link ω) H (S.r i ω) (S.r j ω) S.m (S.fine i j) x -
        marked (S.D.link ω) H (pull (T ω) (S.r i ω)) (pull (T ω) (S.r j ω))
          S.m (S.fine i j) x‖ ≤ C) :
    totalChange (substitute S T) i j ω ≤ C :=
  (screen_price (substitute S T) i j ω _ ((substitute S T).show_eq ω ha)).le.trans (h _)

include hl ht ha hi hj in
theorem default_cost :
    totalChange (substitute S T) i j ω ≤ S.m⁻¹ * costScale L R := by
  refine actual_price S T i j ω ha (fun H => ?_)
  exact all_levels (S.D.link ω) ha H
    S.pos S.small hl (T ω) (ht ω) hi hj (S.fine i j)

include hl ht ha hi hj in
theorem admitted_cost (hd : 0 < d)
    (he : ∀ t, t ≤ d^2 → ∀ x, kinetic (S.D.link ω) x = (t:ℂ) • x → T ω x = x) :
    totalChange (substitute S T) i j ω ≤ d⁻¹ * costScale L R := by
  refine actual_price S T i j ω ha (fun H => ?_)
  exact on_complement (S.D.link ω) ha H
    S.pos S.small hl (T ω) (ht ω) hi hj (S.fine i j) hd he

include hl ht in
theorem mean_cost (h : (substitute S T).Regular)
    (hd : 0 < d) (E : Set Ω) (hE : MeasurableSet E)
    {p : ℝ} (hp : S.μ.real E ≤ p)
    (hu : ∀ᵐ z ∂S.μ, len (S.r i z) ≤ R) (hv : ∀ᵐ z ∂S.μ, len (S.r j z) ≤ R)
    (he : ∀ᵐ z ∂S.μ, z ∉ E → ∀ t, t ≤ d^2 → ∀ x,
       kinetic (S.D.link z) x = (t:ℂ) • x → T z x = x) :
    Integrable (totalChange (substitute S T) i j) S.μ ∧
      (∫ z, totalChange (substitute S T) i j z ∂S.μ) ≤
        (d⁻¹ + p*S.m⁻¹) * costScale L R := by
  letI := S.prob
  rw [add_mul,mul_assoc p]
  refine paid_event (μ := S.μ) (f := totalChange (substitute S T) i j) hE (d⁻¹ * costScale L R) (S.m⁻¹ * costScale L R) (change_meas _ _ _ h) (change_nonneg _ _ _)
    (mul_nonneg (inv_nonneg.mpr hd.le) (costScale_nonneg _ _))
    (mul_nonneg (inv_nonneg.mpr S.pos.le) (costScale_nonneg _ _)) ?_ hp
  filter_upwards [S.support,hu,hv,he] with z hz hz₁ hz₂ hg
  exact ⟨fun ho => admitted_cost S T hl ht i j z hz hz₁ hz₂ hd (hg ho),
    fun _ => default_cost S T hl ht i j z hz hz₁ hz₂⟩

#print axioms XuGap.SharpLow.screen_price
#print axioms XuGap.SharpLow.actual_price
#print axioms XuGap.SharpLow.default_cost
#print axioms XuGap.SharpLow.admitted_cost
#print axioms XuGap.SharpLow.mean_cost

end XuGap.SharpLow
