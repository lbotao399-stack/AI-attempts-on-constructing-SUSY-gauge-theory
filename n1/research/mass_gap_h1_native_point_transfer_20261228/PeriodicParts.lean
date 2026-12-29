import D4Bridge.WardParts

/-! Read the same moving local term on the periodic side. Only the averaged linear functional has to vanish on charge images. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {G E T X : Type*} [Fintype G] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup T] [NormedSpace ℂ T]
    [AddCommGroup X] [Module ℂ X]
variable {a : G → ℂ} {u : G → ℝ → E} {z : E}
    {β : ℝ → ℂ} {ξ : ℂ} {c : FinitePart}

theorem rotation_reading (w : ∑ g, a g = 1) (L : E →ₗ[ℂ] ℂ)
    (x : ℝ → ℂ) (hu : c.HasValue (rotationMean a u) z)
    (test : ∀ g, Tendsto (fun t => x t - L (u g t)) atTop (𝓝 0)) :
    c.value x = L z := by
  have h := tendsto_finset_sum Finset.univ (fun g _ => (test g).const_smul (a g))
  have h' : Tendsto (fun t => x t - L (rotationMean a u t)) atTop (𝓝 0) := by
    simpa only [rotationMean,map_sum,map_smul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_mul,w,one_mul,mul_zero,Finset.sum_const_zero] using h
  rw [← test_finite_part hu L,← sub_eq_zero,← map_sub]
  exact c.limit h'

theorem periodic_value (w : ∑ g, a g = 1) (m : E →ₗ[ℂ] ℂ)
    (hu : c.HasValue (rotationMean a u) z) (hm : m z = 0)
    (test : ∀ g, Tendsto (fun t => ξ - β t - m (u g t)) atTop (𝓝 0)) :
    c.value β = ξ := by
  have h : c.value ((fun _ => ξ) - β) = m z :=
    rotation_reading w m (fun t => ξ - β t) hu test
  rw [map_sub,c.limit tendsto_const_nhds,hm] at h
  exact (sub_eq_zero.mp h).symm

theorem periodic_limit (w : ∑ g, a g = 1) (m : E →ₗ[ℂ] ℂ) (b : X →ₗ[ℂ] E)
    (kill : ∀ y, m (b y) = 0)
    (parts : ∀ f : FinitePart, ∃ y, f.HasValue (rotationMean a u) (b y))
    (test : ∀ g, Tendsto (fun t => ξ - β t - m (u g t)) atTop (𝓝 0)) :
    Tendsto β atTop (𝓝 ξ) := by
  apply universal_limit.mp
  intro f
  obtain ⟨y,hy⟩ := parts f
  exact periodic_value w m hy (kill y) test

#print axioms XuGap.NativeSchwartz.rotation_reading
#print axioms XuGap.NativeSchwartz.periodic_value
#print axioms XuGap.NativeSchwartz.periodic_limit
end XuGap.NativeSchwartz
