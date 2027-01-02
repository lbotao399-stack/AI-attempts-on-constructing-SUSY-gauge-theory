import ActualIntrinsicLocalRarePrefixJan02
import ActualIntrinsicGlobalNestedIntegralJan02

/-! Exact standardized noise radius and ordered rare prefixes
on a canonical trace versus the original class lift (zero
outside its nested saturated trace). No equality of means
needed for this noise-only profile. Actual hard physical
radius separately uses mean and selected raw field. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I J RR:Type}[Fintype I][Fintype J][DecidableEq I][DecidableEq J][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (B:ActualOrdinaryHeldPhysicalCoordinates N J RR)
-- B is actual local saturated Used; A is actual global class.
variable (j:B.used↪A.used)
variable (hloc:∀i,(A.w.loc (j i).val)=(B.w.loc i.val))
variable (z:A.used→ℝ)(u:B.used→ℝ)
variable (hZ:∀i,z (j i)=u i)
variable (hZero:∀i,i∉Set.range j→z i=0)

/-- Actual original same physical standardized Gaussian
color radius on the exact local trace zero lift. The global
class may have unrelated outside completion coordinates;
they are literally zero in the chosen representative lift. -/
theorem actualIntrinsicNoiseRadiusClassLiftReplayJan02(e:Link N.val):
    actualOldOccupiedUsedNoiseRadius432 A z e=
      actualOldOccupiedUsedNoiseRadius432 B u e:=by
  classical
  unfold actualOldOccupiedUsedNoiseRadius432
  congr 1
  let g:A.used→ℝ:=fun i=>if (A.w.loc i.val).1=e then (z i)^2 else 0
  change (∑i:A.used,g i)=∑i:B.used,if (B.w.loc i.val).1=e then (u i)^2 else 0
  have hs:(∑i∈Finset.univ.image j,g i)=(∑i:A.used,g i):=by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hnot:i∉Set.range j:=by
      rintro ⟨k,rfl⟩
      exact hi (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
    simp [g,hZero i hnot]
  rw [←hs,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i _
    simp [g,hloc i,hZ i]
  · intro i _ k _ he
    exact j.injective he

variable (χrare:Link N.val→ℝ→ℝ)
theorem actualIntrinsicRarePrefixClassLiftReplayJan02
    (args:List (Link N.val))(i:Fin args.length):
    actualExplicitRareValueJan02 A χrare args i z=
      actualExplicitRareValueJan02 B χrare args i u:=by
  have h:actualExplicitPhysicalRareProfileJan02 A χrare z=
      actualExplicitPhysicalRareProfileJan02 B χrare u:=by
    funext e
    unfold actualExplicitPhysicalRareProfileJan02
    rw [actualIntrinsicNoiseRadiusClassLiftReplayJan02 A B j hloc z u hZ hZero e]
  simp only [actualExplicitRareValueJan02,h]

theorem actualIntrinsicIntProfileClassLiftReplayJan02
    (χint:Link N.val→ℝ→ℝ)(links:Finset (Link N.val)):
    actualOldOccupiedIntProduct432 A χint links z=
      actualOldOccupiedIntProduct432 B χint links u:=by
  unfold actualOldOccupiedIntProduct432
  apply Finset.prod_congr rfl
  intro e _
  rw [actualIntrinsicNoiseRadiusClassLiftReplayJan02 A B j hloc z u hZ hZero e]
end
end Step17Source.Occupied.Marked
