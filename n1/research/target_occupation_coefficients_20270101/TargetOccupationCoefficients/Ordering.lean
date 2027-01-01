import TargetOccupationCoefficients.Coefficient

/-! The physical centered cofactor does not depend on which order lists the distinct complete pairs. -/

namespace TargetOccupationCoefficients
open YM.CF Filter
open Paper hiding factors word
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
open TargetLocalPairMass
open TargetDistinctPairContacts
open Polynomial
theorem in_order (a : List (Slot N)) (h : a.Nodup) :
    ∃ r ∈ stratum N a.length, r.Perm a := by
  let r := (roster N).filter (fun q => decide (q ∈ a))
  have hs : r.Sublist (roster N) := List.filter_sublist
  have e : r.Perm a := by
    refine (List.perm_ext_iff_of_nodup ((unique N).sublist hs) h).mpr ?_
    intro q
    simp [r,complete]
  exact ⟨r,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr hs),
    e.length_eq.symm⟩,e⟩

theorem same (cut : Paper.Lattice N) (U : GaugeField N) (g : Regular U)
    {l r : List (Slot N)} (hl : l.Nodup) (e : l.Perm r) :
    TargetDistinctPairContacts.cofactor (overlap cut U) (word l 1) =
      TargetDistinctPairContacts.cofactor (overlap cut U) (word r 1) := by
  have hr := e.nodup_iff.mp hl
  have k : switched (overlap cut U) l 1 = switched (overlap cut U) r 1 := by
    have z : switches l 1 = switches r 1 := by
      funext q
      simp only [switches,e.mem_iff]
    simp only [switched,gate,z,e.mem_iff]
  have s := TargetDistinctPairContacts.square _ (overlap_transpose cut U g) l hl 1
  rw [k,← TargetDistinctPairContacts.square _ (overlap_transpose cut U g) r hr] at s
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with u|u
  · exact u
  have p := distinct cut U g l hl zero_le_one le_rfl
  have q := distinct cut U g r hr zero_le_one le_rfl
  rw [u] at p
  rw [u,le_antisymm (neg_nonneg.mp p) q,neg_zero]

end
end TargetOccupationCoefficients

#print axioms TargetOccupationCoefficients.in_order
#print axioms TargetOccupationCoefficients.same
