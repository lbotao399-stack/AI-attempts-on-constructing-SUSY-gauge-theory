import TargetThinRank.Kernel

/-! Componentwise convergence on a single basis supplies operator norm convergence. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}

variable [FiniteDimensional ℂ E] {J : Type} [Fintype J]
    {b : Module.Basis J ℂ E}
variable {Ω : Type} {l : Filter Ω} {A : Ω → I → E →L[ℂ] ℂ}

theorem resolution (b : Module.Basis J ℂ E) (g : E →L[ℂ] ℂ) :
    g = ∑ j, g (b j) • (b.coord j).toContinuousLinearMap := by
  ext x
  have t := congrArg g (b.sum_repr x)
  simp only [map_sum,map_smul,smul_eq_mul] at t
  rw [_root_.sum_apply,← t]
  apply Finset.sum_congr rfl
  intro j _
  rw [_root_.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem component_limit {g : Ω → E →L[ℂ] ℂ} {z : E →L[ℂ] ℂ}
    (h : ∀ j, Tendsto (fun k => g k (b j)) l (𝓝 (z (b j)))) :
    Tendsto g l (𝓝 z) := by
  have t := tendsto_finsetSum Finset.univ fun j _ =>
    (h j).smul (tendsto_const_nhds (x := (b.coord j).toContinuousLinearMap))
  simp only [← resolution] at t
  exact t

end
end TargetThinRank

#print axioms TargetThinRank.resolution
#print axioms TargetThinRank.component_limit
