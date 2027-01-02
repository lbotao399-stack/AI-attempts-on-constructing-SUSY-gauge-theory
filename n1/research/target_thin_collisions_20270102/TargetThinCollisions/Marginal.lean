import TargetThinCollisions.Exchange
import TargetThinCollisions.Sandwich

/-! A prescribed pair of positions in the occupation has the same near-event price as any other distinct pair. -/

namespace TargetThinCollisions
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding factors word
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {d h a : ℝ}

def hit (a d h : ℝ) (i k : Fin j) (v : Fin j → Slot N) : Prop :=
  near d h (locations a (shape v) i) (locations a (shape v) k)

def pairCost (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (a d h : ℝ) (i k : Fin j) : ℂ :=
  ∑ v ∈ injective N j with hit a d h i k v, weight β hc v

theorem relabel (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (a d h : ℝ)
    (i k : Fin j) (σ : Equiv.Perm (Fin j)) :
    pairCost N β hc a d h (σ i) (σ k) = pairCost N β hc a d h i k := by
  refine sum_bij (fun v _ => v ∘ σ) ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.comp σ.injective⟩,he⟩
  · intro v _ w _ e
    funext t
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun e (σ.symm t)
  · intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    refine ⟨v ∘ σ.symm,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hv).2.comp σ.symm.injective⟩,?_⟩,?_⟩
    · simpa only [hit,locations,shape,Function.comp_apply,Equiv.symm_apply_apply] using he
    · funext t
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
  · intro v hv
    exact (exchange β hc (mem_filter.mp (mem_filter.mp hv).1).2 σ).symm

theorem all_pairs (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (a d h : ℝ)
    {i k s t : Fin j} (u : i ≠ k) (v : s ≠ t) :
    pairCost N β hc a d h i k = pairCost N β hc a d h s t := by
  obtain ⟨σ,f,g⟩ := relocate u v
  rw [← relabel N β hc a d h i k σ,f,g]

end
end TargetThinCollisions

#print axioms TargetThinCollisions.hit
#print axioms TargetThinCollisions.pairCost
#print axioms TargetThinCollisions.relabel
#print axioms TargetThinCollisions.all_pairs
