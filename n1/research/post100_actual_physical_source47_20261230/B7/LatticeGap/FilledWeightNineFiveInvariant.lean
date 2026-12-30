import LatticeGap.FilledColorTripleInvariant
/-! Actual literal finite higher-field gauge singlets, keeping all stencil
right inverses as supplied from the smooth jet selection. -/
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01
namespace LatticeGap.FilledAdjointOrientation

def gen (l : Letter) (c : Fin 3) : Raw := FreeAlgebra.ι ℂ (l,c)
def pair (l k : Letter) : Raw := ∑ c : Fin 3, gen l c * gen k c

theorem pair_mem (l k : Letter) (w : ℕ) (hw : l.weight+k.weight ≤ w) :
    pair l k ∈ polyDim w := by
  refine ⟨?_,fun u => FilledWeightFour.colorPair_invariant u _ _
    (fun c => by simp [gen,turn]) (fun c => by simp [gen,turn])⟩
  apply Submodule.sum_mem
  intro c _
  apply Submodule.subset_span
  refine ⟨[(l,c),(k,c)],by simp,?_,?_⟩
  · simpa [wordWeight] using hw
  · simp [word,gen]

theorem gen_triple_mem (l k m : Letter) (w : ℕ)
    (hw : l.weight+k.weight+m.weight ≤ w) :
    triple (gen l) (gen k) (gen m) ∈ polyDim w := by
  refine ⟨?_, fun u => triple_invariant u _ _ _
    (fun c => by simp [gen,turn]) (fun c => by simp [gen,turn]) (fun c => by simp [gen,turn])⟩
  unfold triple
  apply Submodule.sum_mem
  intro p _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨[(l,p.1),(k,p.2.1),(m,p.2.2)],by simp,?_,?_⟩
  · simpa [wordWeight,Nat.add_assoc] using hw
  · simp [word,gen,mul_assoc]

end LatticeGap.FilledAdjointOrientation

namespace LatticeGap.FilledWeightNineHalves
open FilledAdjointOrientation

theorem fd_mem (ρ σ μ α : Fin 4) : fdSinglet ρ σ μ α ∈ polyDim 9 := by
  simpa [fdSinglet,fdRaw,pair,gen,word] using
    pair_mem (.curv [] ρ σ) (.gluino [μ] α) 9 (by simp [Letter.weight])

theorem df_mem (ρ σ μ α : Fin 4) : dfSinglet ρ σ μ α ∈ polyDim 9 := by
  simpa [dfSinglet,dfRaw,pair,gen,word] using
    pair_mem (.curv [μ] ρ σ) (.gluino [] α) 9 (by simp [Letter.weight])

theorem cubic_mem (α β γ : Fin 4) : cubicSinglet α β γ ∈ polyDim 9 := by
  simpa [triple_explicit,cubicSinglet,cubicRaw,gen,word,mul_assoc] using
    gen_triple_mem (.gluino [] α) (.gluino [] β) (.gluino [] γ) 9 (by simp [Letter.weight])

theorem top_mem (J : DFIndex → FullDFIndex → ℂ) (p : TopIndex) :
    topRaw J p ∈ polyDim 9 := by
  rcases p with p|p|p
  · exact fd_mem _ _ _ _
  · exact Submodule.sum_mem _ (fun q _ => Submodule.smul_mem _ _ (df_mem _ _ _ _))
  · exact cubic_mem _ _ _

end LatticeGap.FilledWeightNineHalves

namespace LatticeGap.FilledWeightFive
open FilledAdjointOrientation

theorem second_mem (μ ν α β : Fin 4) : secondSinglet μ ν α β ∈ polyDim 10 := by
  have h1 := pair_mem (.gluino [] α) (.gluino [μ,ν] β) 10 (by simp [Letter.weight])
  have h2 := pair_mem (.gluino [] α) (.gluino [ν,μ] β) 10 (by simp [Letter.weight])
  simpa [secondSinglet,secondSymPair,secondRaw,pairRaw,pair,gen,word,smul_add,Finset.sum_add_distrib,Finset.smul_sum]
    using (Submodule.smul_mem (polyDim 10) (1/2:ℂ) (add_mem h1 h2))

theorem grad_mem (μ ν α β : Fin 4) : gradSinglet μ ν α β ∈ polyDim 10 := by
  simpa [gradSinglet,gradRaw,pairRaw,pair,gen,word] using
    pair_mem (.gluino [μ] α) (.gluino [ν] β) 10 (by simp [Letter.weight])

theorem fdf_mem (ρ σ ξ ν μ : Fin 4) : fdfSinglet ρ σ ξ ν μ ∈ polyDim 10 := by
  simpa [fdfSinglet,fdfRaw,pair,gen,word] using
    pair_mem (.curv [] ρ σ) (.curv [μ] ξ ν) 10 (by simp [Letter.weight])

theorem fll_mem (ρ σ α β : Fin 4) : fllSinglet ρ σ α β ∈ polyDim 10 := by
  simpa [triple_explicit,fllSinglet,fllRaw,gen,word,mul_assoc] using
    gen_triple_mem (.curv [] ρ σ) (.gluino [] α) (.gluino [] β) 10 (by simp [Letter.weight])

theorem top_mem (J : FDFIndex → FullFDFIndex → ℂ) (p : TopIndex) :
    topRaw J p ∈ polyDim 10 := by
  rcases p with p|p|p|p
  · exact Submodule.sum_mem _ (fun q _ => Submodule.smul_mem _ _ (fdf_mem _ _ _ _ _))
  · exact second_mem _ _ _ _
  · exact grad_mem _ _ _ _
  · exact fll_mem _ _ _ _

end LatticeGap.FilledWeightFive

#print axioms LatticeGap.FilledAdjointOrientation.pair_mem
#print axioms LatticeGap.FilledAdjointOrientation.gen_triple_mem
#print axioms LatticeGap.FilledWeightNineHalves.fd_mem
#print axioms LatticeGap.FilledWeightNineHalves.df_mem
#print axioms LatticeGap.FilledWeightNineHalves.cubic_mem
#print axioms LatticeGap.FilledWeightNineHalves.top_mem
#print axioms LatticeGap.FilledWeightFive.second_mem
#print axioms LatticeGap.FilledWeightFive.grad_mem
#print axioms LatticeGap.FilledWeightFive.fdf_mem
#print axioms LatticeGap.FilledWeightFive.fll_mem
#print axioms LatticeGap.FilledWeightFive.top_mem
end
