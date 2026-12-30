import WkExtension
import WkClaim
import WkPrim

/-!
# A compact primitive on the entire causal neighborhood
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

theorem lift_clock {η : ℝ → ℂ} (s : ContDiff ℝ ∞ η) (k : HasCompactSupport η)
    {ρ : ℝ} :
    ∃ f : Test, HasCompactSupport f ∧ Plateau ρ f η := by
  obtain ⟨a,pa,b⟩ := bound_support k
  obtain ⟨g,c,z,d⟩ := time_extension s
    (isCompact_closedBall (0:E4) (√(a^2+(ρ+a)^2)))
  refine ⟨g,c,fun x hx => ?_⟩
  by_cases e : η (x 0) = 0
  · exact (z _ e).trans e.symm
  have hi := b (x 0) e
  exact d _ (in_ball hi.le (Real.sqrt_le_iff.mp (show √(spaceSq x) ≤ ρ+a by linarith)).2)

theorem primitive_difference {η θ : ℝ → ℂ}
    (s : ContDiff ℝ ∞ η) (k : HasCompactSupport η) (m : (∫ t, η t) = 1)
    (s' : ContDiff ℝ ∞ θ) (k' : HasCompactSupport θ) (m' : (∫ t, θ t) = 1)
    {ρ : ℝ} :
    ∃ (f : Test) (Φ : ℝ → ℂ), Plateau ρ f Φ ∧ ∀ t, HasDerivAt Φ (η t - θ t) t := by
  have i : Integrable η := s.continuous.integrable_of_hasCompactSupport k
  have j : Integrable θ := s'.continuous.integrable_of_hasCompactSupport k'
  have e : (∫ x, (η - θ) x) = 0 := by
    simp only [Pi.sub_apply,integral_sub i j,m,m',sub_self]
  have cc : HasCompactSupport (η - θ) := by
    refine (k.isCompact.union k'.isCompact).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal ?_ (k.isCompact.isClosed.union k'.isCompact.isClosed))
    intro x hx
    by_contra v
    have r : η x = 0 := by
      by_contra z
      exact v (Or.inl (subset_tsupport _ z))
    have t : θ x = 0 := by
      by_contra z
      exact v (Or.inr (subset_tsupport _ z))
    exact hx (by simp [r,t])
  obtain ⟨Φ,a,b,l⟩ := primitive (s.sub s') cc e
  obtain ⟨f,_,d⟩ := lift_clock (ρ := ρ) a b
  exact ⟨f,Φ,d,l⟩

#print axioms WeakWard.lift_clock
#print axioms WeakWard.primitive_difference
end WeakWard
