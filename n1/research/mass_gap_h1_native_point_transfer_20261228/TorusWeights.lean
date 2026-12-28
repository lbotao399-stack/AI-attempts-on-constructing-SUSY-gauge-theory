import D4Bridge.WeightInterpolation

/-! Recover a full torus evaluation from the cyclic moments at the separating frequency. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] {I : Type}

theorem weight_pow (a b : ℤ) (t : ℂ) (n : ℕ) :
    torusWeight a b (t^n) = torusWeight a b t ^ n := by
  rw [torusWeight,torusWeight,map_pow,mul_pow]
  simp only [← zpow_natCast,← zpow_mul,mul_comm (n:ℤ)]

theorem recover_torus [Fintype I] (p q : I → ℤ) (v : I → V)
    {i j : ℤ} {x : V} (h : ∀ n : ℕ,
      ∑ k, torusWeight (p k) (q k) (spinFrequency^n) • v k =
        torusWeight i j spinFrequency ^ n • x) (t : ℂ) :
    ∑ k, torusWeight (p k) (q k) t • v k = torusWeight i j t • x := by
  let F : ℤ × ℤ → ℂ := fun y => torusWeight y.1 y.2 spinFrequency
  have inj : Function.Injective F := by
    intro a b e
    exact Prod.ext (weight_unique e).1 (weight_unique e).2
  let f (z : ℂ) := torusWeight (Function.invFun F z).1 (Function.invFun F z).2 t
  have e (a b : ℤ) : f (torusWeight a b spinFrequency) = torusWeight a b t := by
    have eq : Function.invFun F (torusWeight a b spinFrequency) = (a,b) :=
      Function.leftInverse_invFun inj (a,b)
    simp only [f,eq]
  simp_rw [weight_pow] at h
  simpa only [e] using frequency_sum Finset.univ
    (fun k => torusWeight (p k) (q k) spinFrequency) (torusWeight i j spinFrequency) v x h f

#print axioms XuGap.NativeSchwartz.weight_pow
#print axioms XuGap.NativeSchwartz.recover_torus
end XuGap.NativeSchwartz
