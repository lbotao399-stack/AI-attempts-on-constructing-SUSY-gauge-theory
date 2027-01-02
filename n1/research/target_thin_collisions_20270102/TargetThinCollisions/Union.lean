import TargetThinCollisions.Edges

/-! The whole local price is sandwiched between one marginal and its unordered multiplicity. -/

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

theorem charge {v : Fin j → Slot N} (a d h : ℝ) (z : ℂ) (hz : 0 ≤ z) :
    (if collision d h (locations a (shape v)) then z else 0) ≤
      ∑ e ∈ edges j, if hit a d h e.snd e.fst v then z else 0 := by
  have p : ∀ e ∈ edges j, 0 ≤ if hit a d h e.snd e.fst v then z else 0 :=
    fun _ _ => ite_nonneg hz le_rfl
  split
  · rename_i he
    obtain ⟨i,k,u,f⟩ := he
    have w : (⟨k,i⟩ : Edge j) ∈ edges j :=
      mem_sigma.mpr ⟨mem_univ _,mem_Iio.mpr u⟩
    have b := single_le_sum (f := fun e : Edge j => if hit a d h e.snd e.fst v then z else 0) p w
    have h' : hit a d h (⟨k,i⟩ : Edge j).snd (⟨k,i⟩ : Edge j).fst v := f
    rw [if_pos h'] at b
    exact b
  · exact sum_nonneg p

theorem union_bound (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (a d h : ℝ)
    {i k : Fin j} (g : i ≠ k) :
    localWeight N β hc a d h j ≤
      (j.choose 2 : ℂ) * pairCost N β hc a d h i k := by
  rw [← edge_price N β hc a d h g, localWeight, Finset.sum_filter]
  unfold pairCost
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact sum_le_sum fun v hv => charge a d h _ (weight_nn β hc (mem_filter.mp hv).2)

end
end TargetThinCollisions

#print axioms TargetThinCollisions.charge
#print axioms TargetThinCollisions.union_bound
