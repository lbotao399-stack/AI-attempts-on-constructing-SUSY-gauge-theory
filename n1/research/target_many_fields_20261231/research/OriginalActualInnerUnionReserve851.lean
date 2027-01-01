import OriginalActualInnerOwnerRefinement851
import OriginalActualOwnerEnergyBinding851
import Mathlib.Tactic

/-! Original (11.5) inner H2 raw mask of one full owner C is the
disjoint union of the ACTUAL original 20r components A inside C.
The same six physical anchor rows are summed once. Local native
raw reserves on these actual A pay the exact full chosen seed count. -/
namespace XuGap.ActualInnerUnionReserve851
open NativeSchwartz ActualSeedOwnerCardinality851 ActualInnerOwnerRefinement851
 ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyBinding851
open scoped BigOperators
noncomputable section
variable {X Seed F B C K:Type}[PseudoMetricSpace X][Fintype X][Fintype Seed]
 [Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq C]

def actualInnerUnionMask (sites:Seed→Finset X)(r:ℝ)(C0:originalFullSeedComponent851 sites r)(x:X):Bool:=by
  classical
  exact decide (∃ A∈actualInnerOwnersOfFull sites r C0,actualInnerMask sites r A x=true)

theorem actualInnerUnionMem (sites:Seed→Finset X)(r:ℝ)(C0:originalFullSeedComponent851 sites r)(x:X):
    actualInnerUnionMask sites r C0 x=true↔
      ∃ A∈actualInnerOwnersOfFull sites r C0,actualInnerMask sites r A x=true:=by
  classical simp [actualInnerUnionMask]

theorem actualInnerMaskSum {I:Type}[Fintype I](sites:Seed→Finset X)(r:ℝ)(hr:0≤r)
    (C0:originalFullSeedComponent851 sites r)(anchor:I→X)(v:I→ℝ):
    (∑ i:I,if actualInnerUnionMask sites r C0 (anchor i) then v i else 0)=
      ∑ A∈actualInnerOwnersOfFull sites r C0,∑ i:I,if actualInnerMask sites r A (anchor i) then v i else 0:=by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:actualInnerUnionMask sites r C0 (anchor i)=true
  · obtain ⟨A,hA,hAi⟩:=(actualInnerUnionMem sites r C0 (anchor i)).mp h
    rw [if_pos h,Finset.sum_eq_single A]
    · simp [hAi]
    · intro B _ hBA
      have hh:actualInnerMask sites r B (anchor i)≠true:=fun hb=>
        hBA (actualInnerMasksDisjoint sites r hr B A (anchor i) hb hAi)
      simp [hh]
    · simp [hA]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro A hA
    have hh:actualInnerMask sites r A (anchor i)≠true:=fun hAi=>
      h ((actualInnerUnionMem sites r C0 (anchor i)).mpr ⟨A,hA,hAi⟩)
    simp [hh]

theorem actualInnerRawPartition (sites:Seed→Finset X)(r:ℝ)(hr:0≤r)(C0:originalFullSeedComponent851 sites r)
    (fine:F→X)(noise:B→X)(coarse:C→X)(compl:K→X)(D:Rows F B C K):
    rawOwnedEnergy (actualInnerUnionMask sites r C0) fine noise coarse compl D=
      ∑ A∈actualInnerOwnersOfFull sites r C0,rawOwnedEnergy (actualInnerMask sites r A) fine noise coarse compl D:=by
  simp only [←rawAnchorExact]
  exact actualInnerMaskSum sites r hr C0 (rawAnchor fine noise coarse compl) (rawValue D)

theorem actualFullInnerRawReserve (sites:Seed→Finset X)(r:ℝ)(hr:0≤r)(C0:originalFullSeedComponent851 sites r)
    (fine:F→X)(noise:B→X)(coarse:C→X)(compl:K→X)(D:Rows F B C K)(c t:ℝ)
    (hLocal:∀ A∈actualInnerOwnersOfFull sites r C0,
      c*t^2*((actualInnerSeeds sites r A).card:ℝ)≤rawOwnedEnergy (actualInnerMask sites r A) fine noise coarse compl D):
    c*t^2*(nativeOwnerCount sites r C0:ℝ)≤
      rawOwnedEnergy (actualInnerUnionMask sites r C0) fine noise coarse compl D:=by
  classical
  rw [actualInnerRawPartition sites r hr C0 fine noise coarse compl D]
  have hh: (∑ A∈actualInnerOwnersOfFull sites r C0,((actualInnerSeeds sites r A).card:ℝ))=
      (nativeOwnerCount sites r C0:ℝ):=by exact_mod_cast actualInnerCountPartition sites r hr C0
  rw [←hh,Finset.mul_sum]
  exact Finset.sum_le_sum hLocal

end
end XuGap.ActualInnerUnionReserve851
#print axioms XuGap.ActualInnerUnionReserve851.actualInnerUnionMem
#print axioms XuGap.ActualInnerUnionReserve851.actualInnerMaskSum
#print axioms XuGap.ActualInnerUnionReserve851.actualInnerRawPartition
#print axioms XuGap.ActualInnerUnionReserve851.actualFullInnerRawReserve
