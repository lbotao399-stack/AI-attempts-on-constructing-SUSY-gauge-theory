import D4Bridge.PairSamples
import XuGap.CartesianComplete

/-! A scaled moment against a fixed test is bilinear in the original ordered fields, even before passing to the limit. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical TensorProduct
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
variable {V I : Type} [AddCommGroup V] [Module ℂ V]
    {G : SphereFlows PlanePair} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : AngleModes ρ G E} {O : WilsonTable E V} {P₀ : Separated I V} {A₀ : SiteData I V}
    {b : Bool} {v w : V} {m d : ℕ}
def errorForm (A : AngleModes ρ G E) (O : WilsonTable E V) (P₀ : Separated I V)
    (A₀ : SiteData I V) (k : I) (t : ℝ) : SpherePair V :=
  LinearMap.mk₂ ℂ (fun v w => O.angularError A P₀ A₀ v w k t)
    (by intro v v' w; ext ω
        simp only [WilsonTable.angularError,WilsonTable.prediction,map_add,LinearMap.add_apply,
          ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.coe_mk,
          O.observe,WilsonTable.value,smul_add,Finset.sum_add_distrib]
        abel)
    (by intro c v w; ext ω
        simp only [WilsonTable.angularError,WilsonTable.prediction,map_smul,LinearMap.smul_apply,
          ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk,
          O.observe,WilsonTable.value,smul_sub]
        simp_rw [smul_comm _ c,← Finset.smul_sum,map_smul])
    (by intro v w w'; ext ω
        simp only [WilsonTable.angularError,WilsonTable.prediction,map_add,
          ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.coe_mk,
          O.observe,WilsonTable.value,smul_add,Finset.sum_add_distrib]
        abel)
    (by intro c v w; ext ω
        simp only [WilsonTable.angularError,WilsonTable.prediction,map_smul,
          ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk,
          O.observe,WilsonTable.value,smul_sub]
        simp_rw [smul_comm _ c,← Finset.smul_sum,map_smul])

theorem swap_moment (ρ : SphereLaw) (f g : AngleTest) :
    ρ.moment f g = ρ.moment g f := by
  apply integral_congr_ae
  filter_upwards with ω
  rw [mul_comm]

def vanishingMoment (ρ : SphereLaw) (b : Bool) (h : AngleTest) :
    Submodule ℂ (ℝ → AngleTest) where
  carrier := {M | Tendsto (fun t => SiteData.rate b t * ρ.moment h (M t)) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    simp only [mem_setOf_eq,Pi.add_apply,map_add,mul_add] at *
    simpa only [zero_add] using hp.add hq
  smul_mem' := by
    intro c p hp
    simp only [mem_setOf_eq,Pi.smul_apply,map_smul,smul_eq_mul,
      mul_left_comm (SiteData.rate _ _) c] at *
    simpa only [mul_zero] using hp.const_mul c

theorem moments_of_samples {Y : ModePolynomial A} {S : Finset (V × V)}
    (h : ∀ p ∈ S, SiteData.moments P₀ A₀ Y O b p.1 p.2)
    (e : v ⊗ₜ[ℂ] w ∈ pairSpan S) : SiteData.moments P₀ A₀ Y O b v w := by
  intro k n hn σ
  let B : V →ₗ[ℂ] V →ₗ[ℂ] (ℝ → AngleTest) :=
    LinearMap.mk₂ ℂ (fun v w t => errorForm A O P₀ A₀ k t v w)
      (by intros; ext1; simp) (by intros; ext1; simp)
      (by intros; ext1; simp) (by intros; ext1; simp)
  have swap (x y : V) : SiteData.moments P₀ A₀ Y O b x y →
      B x y ∈ vanishingMoment ρ b (angleMonomial σ) := by
    intro a
    change Tendsto (fun t => SiteData.rate b t * ρ.moment (angleMonomial σ)
      (O.angularError A P₀ A₀ x y k t)) atTop (𝓝 0)
    simp_rw [swap_moment ρ (angleMonomial σ)]
    exact a k n hn σ
  change Tendsto (fun t => SiteData.rate b t * ρ.moment (O.angularError A P₀ A₀ v w k t)
    (angleMonomial σ)) atTop (𝓝 0)
  simp_rw [swap_moment ρ _ (angleMonomial σ)]
  exact pair_test B (vanishingMoment ρ b (angleMonomial σ))
    (fun p hp => swap _ _ (h p hp)) e

#print axioms XuGap.NativeSchwartz.errorForm
#print axioms XuGap.NativeSchwartz.swap_moment
#print axioms XuGap.NativeSchwartz.vanishingMoment
#print axioms XuGap.NativeSchwartz.moments_of_samples
end XuGap.NativeSchwartz
