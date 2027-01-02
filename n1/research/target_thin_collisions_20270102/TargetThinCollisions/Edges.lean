import TargetThinCollisions.Marginal

/-! Count each unordered pair once. The lower and upper comparisons keep every repeated site with distinct spin labels. -/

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

abbrev Edge (j : ℕ) := (_ : Fin j) × Fin j

def edges (j : ℕ) : Finset (Edge j) := univ.sigma fun k => Iio k

theorem count_edges (j : ℕ) : (edges j).card = j.choose 2 := by
  rw [edges,card_sigma]
  simp_rw [Fin.card_Iio]
  exact (Fin.sum_univ_eq_sum_range (fun i => i) j).trans
    ((sum_range_id j).trans (Nat.choose_two_right j).symm)

theorem pair_sub (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (a d h : ℝ)
    {i k : Fin j} (g : i < k) :
    pairCost N β hc a d h i k ≤ localWeight N β hc a d h j := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1,i,k,g,(mem_filter.mp hv).2⟩
  · exact fun v hv _ => weight_nn β hc (mem_filter.mp (mem_filter.mp hv).1).2

theorem edge_price (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (a d h : ℝ)
    {i k : Fin j} (g : i ≠ k) :
    ∑ e ∈ edges j, pairCost N β hc a d h e.snd e.fst =
      (j.choose 2 : ℂ) * pairCost N β hc a d h i k := by
  calc
    _ = ∑ _e ∈ edges j, pairCost N β hc a d h i k :=
      sum_congr rfl fun e he => all_pairs N β hc a d h
        (mem_Iio.mp (mem_sigma.mp he).2).ne g
    _ = _ := by rw [sum_const,count_edges,nsmul_eq_mul]

end
end TargetThinCollisions

#print axioms TargetThinCollisions.Edge
#print axioms TargetThinCollisions.edges
#print axioms TargetThinCollisions.count_edges
#print axioms TargetThinCollisions.pair_sub
#print axioms TargetThinCollisions.edge_price
