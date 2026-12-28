import XuGap.EuclideanError

/-!
# An integrated power bound supplies all finite moment hypotheses
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap
attribute [local instance] sphere_compact

variable {n m : ℕ} {D : Submodule ℂ AngleTest}
variable {G : SphereFlows PlanePair} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : AngleModes ρ G E} (Y : ModePolynomial A)
variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P₀ : Separated I V}
    {A₀ : SiteData I V} {O : WilsonTable E V} {v w : V}

def SiteData.powerError (P₀ : Separated I V) (A₀ : SiteData I V)
    (A : AngleModes ρ G E) (O : WilsonTable E V) (b : Bool) (v w : V) :=
  ∀ k, ∃ B δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in atTop,
    ‖SiteData.rate b t‖ * (∫ ω : UnitSphere₃, ‖A₀.obs k (relativeSite t ω.val) v w -
      P₀.eval k (O.value v w (1,A.eval ω) t)‖ ∂ρ.μ) ≤ B * Real.exp (-δ*t)

variable {b : Bool}

theorem SiteData.powerError.limit (h : SiteData.powerError P₀ A₀ A O b v w) (k : I) :
    Tendsto (fun t => ‖SiteData.rate b t‖ * ∫ ω, ‖O.angularError A P₀ A₀ v w k t ω‖ ∂ρ.μ)
      atTop (𝓝 0) := by
  obtain ⟨B,δ,hd,hb⟩ := h k
  have z : Tendsto (fun t : ℝ => -δ * t) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hd)).mpr tendsto_id
  have a := (Real.tendsto_exp_atBot.comp z).const_mul B
  rw [mul_zero] at a
  refine squeeze_zero' (Eventually.of_forall fun t => mul_nonneg (norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)) ?_ a
  filter_upwards [hb,eventually_radial (A₀.pos k)] with t ht ham
  simp_rw [O.angularError_apply A P₀ A₀ v w k t ham]
  exact ht

theorem SiteData.powerError.moments (h : SiteData.powerError P₀ A₀ A O b v w) :
    SiteData.moments P₀ A₀ Y O b v w := by
  intro k n _ σ
  exact ρ.smallTests_of_L1 _ _ (h.limit k) (angleMonomial σ)

#print axioms XuGap.SiteData.powerError.limit
#print axioms XuGap.SiteData.powerError.moments

end XuGap
