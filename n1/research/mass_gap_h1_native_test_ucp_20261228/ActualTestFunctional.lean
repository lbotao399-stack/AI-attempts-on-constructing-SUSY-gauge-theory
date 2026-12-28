import XuGap.ActualTestLocal
noncomputable section
open Set Topology
open scoped SchwartzMap
namespace XuGap

theorem actualTestFunctional_zero_spanClosure
    (L : 𝓢(Momentum,ℂ) →L[ℂ] ℂ) (A : Set 𝓢(Momentum,ℂ))
    (hA : ∀ f ∈ A, L f=0) (f : 𝓢(Momentum,ℂ))
    (hf : f ∈ closure (Submodule.span ℂ A : Set 𝓢(Momentum,ℂ))) : L f=0 := by
  have hspan : Submodule.span ℂ A ≤ LinearMap.ker L.toLinearMap :=
    Submodule.span_le.2 hA
  have hclosed : IsClosed (LinearMap.ker L.toLinearMap : Set 𝓢(Momentum,ℂ)) :=
    isClosed_singleton.preimage L.continuous
  exact (closure_minimal hspan hclosed hf)

theorem actualTestFunctional_zero_of_limit
    (L : 𝓢(Momentum,ℂ) →L[ℂ] ℂ) (f : 𝓢(Momentum,ℂ))
    (g : ℕ → 𝓢(Momentum,ℂ)) (hg : Filter.Tendsto g Filter.atTop (𝓝 f))
    (hzero : ∀ n, L (g n)=0) : L f=0 := by
  have h := (L.continuous.tendsto f).comp hg
  have h' : Filter.Tendsto (fun n => L (g n)) Filter.atTop (𝓝 (0:ℂ)) := by
    simp only [hzero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h h'

#print axioms XuGap.actualTestFunctional_zero_spanClosure
#print axioms XuGap.actualTestFunctional_zero_of_limit
end XuGap
