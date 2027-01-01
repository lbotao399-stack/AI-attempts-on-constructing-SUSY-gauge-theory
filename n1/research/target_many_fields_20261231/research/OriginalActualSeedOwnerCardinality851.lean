import OriginalActualFullIncidentNativeCombined432
import Mathlib.Tactic

/-! Actual origin seed counts for the reviewed complete owner product.
Count each typed actual original seed label in its true connected
component once, never an independent Nowner or number of halos. -/
namespace XuGap.ActualSeedOwnerCardinality851
open NativeSchwartz
open scoped BigOperators
noncomputable section
variable {X Seed:Type}[PseudoMetricSpace X][Fintype X][Fintype Seed]

def nativeOwnerSeeds (sites:Seed→Finset X)(r:ℝ)(c:originalFullSeedComponent851 sites r):Finset Seed:=by
  classical exact Finset.univ.filter (fun s=>originalFullSeedOwner851 sites r s=c)

def nativeOwnerCount (sites:Seed→Finset X)(r:ℝ)(c:originalFullSeedComponent851 sites r):ℕ:=
  (nativeOwnerSeeds sites r c).card

theorem nativeOwnerMembership (sites:Seed→Finset X)(r:ℝ)(c:originalFullSeedComponent851 sites r)(s:Seed):
    s∈nativeOwnerSeeds sites r c ↔ originalFullSeedOwner851 sites r s=c:=by
  classical simp [nativeOwnerSeeds]

theorem nativeOwnerSeedPartition (sites:Seed→Finset X)(r:ℝ):
    letI:=Classical.decEq (originalFullSeedComponent851 sites r)
    ∑ c∈Finset.univ.image (originalFullSeedOwner851 sites r),nativeOwnerCount sites r c=Fintype.card Seed:=by
  classical
  simpa [nativeOwnerCount,nativeOwnerSeeds] using
    (Finset.card_eq_sum_card_image (originalFullSeedOwner851 sites r) (Finset.univ:Finset Seed)).symm

theorem nativeOwnerNonempty (sites:Seed→Finset X)(r:ℝ)(c:originalFullSeedComponent851 sites r)
    (h:∃ s,originalFullSeedOwner851 sites r s=c):0<nativeOwnerCount sites r c:=by
  obtain ⟨s,hs⟩:=h
  exact Finset.card_pos.mpr ⟨s,(nativeOwnerMembership sites r c s).mpr hs⟩

theorem actualOwnerProductPrice (sites:Seed→Finset X)(r B:ℝ):
    letI:=Classical.decEq (originalFullSeedComponent851 sites r)
    (∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),
      Real.exp (-B*(nativeOwnerCount sites r c:ℝ)))=Real.exp (-B*(Fintype.card Seed:ℝ)):=by
  classical
  rw [←Real.exp_sum,←Finset.mul_sum]
  rw [←Nat.cast_sum,nativeOwnerSeedPartition]

end
end XuGap.ActualSeedOwnerCardinality851
#print axioms XuGap.ActualSeedOwnerCardinality851.nativeOwnerMembership
#print axioms XuGap.ActualSeedOwnerCardinality851.nativeOwnerSeedPartition
#print axioms XuGap.ActualSeedOwnerCardinality851.nativeOwnerNonempty
#print axioms XuGap.ActualSeedOwnerCardinality851.actualOwnerProductPrice
