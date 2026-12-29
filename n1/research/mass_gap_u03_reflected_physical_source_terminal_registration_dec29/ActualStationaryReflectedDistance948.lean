import XuGap.ActualStationaryReflectedEndpoint948
import XuGap.ActualStationaryReflectedRoster948

/-! Distances in the same literal physical signed-path geometry;
the third-coordinate reflection only exchanges positive and
negative steps and preserves every winding length. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedDistance948
open scoped BigOperators Matrix
open XuGap.MagneticGrid
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryReflectedBandWidth948 XuGap.ActualStationaryReflectedEndpoint948
open XuGap.ActualStationaryReflectedRoster948
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualFiniteSU2OverlapU01 (Slot)
local notation "PSite" => XuGap.ActualFiniteSU2OverlapU01.Site
variable {n:ℕ} [NeZero n]

theorem length_turn (r:Index):indexNatLength (turnA r)=indexNatLength r := by
  unfold indexNatLength
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:i=2 <;> simp [turnA,hi]

theorem originalLength_exists (x y:PSite n):
    ∃ m:ℕ,∃ r:Index,physicalEndpoint x r=y ∧ indexNatLength r=m := by
  obtain ⟨r,hr⟩:=torusShift_onto n (neutralSite n x) (neutralSite n y)
  refine ⟨indexNatLength (turnA r),turnA r,?_,rfl⟩
  apply (physicalEndpoint_iff x y (turnA r)).mp
  rw [turnA_twice]
  exact hr

def originalDist (x y:PSite n):ℕ:=by
  classical
  exact Nat.find (originalLength_exists x y)

theorem originalDist_eq (x y:PSite n):
    originalDist x y=torusNatDist n (neutralSite n x) (neutralSite n y) := by
  classical
  apply le_antisymm
  · obtain ⟨r,hr,hl⟩:=torusNatDist_spec n (neutralSite n x) (neutralSite n y)
    unfold originalDist
    have h:physicalEndpoint x (turnA r)=y:=by
      apply (physicalEndpoint_iff x y (turnA r)).mp
      rwa [turnA_twice]
    exact Nat.find_min' (originalLength_exists x y) ⟨turnA r,h,(length_turn r).trans hl⟩
  · obtain ⟨r,hr,hl⟩:=Nat.find_spec (originalLength_exists x y)
    have h:=torusNatDist_le n (neutralSite n x) (neutralSite n y) (turnA r)
      ((physicalEndpoint_iff x y r).mpr hr)
    rwa [length_turn,hl] at h

theorem reflected_distance (i j:FullIndex n):
    nd (fun (x y:Slot n)=>(originalDist x.1 y.1:ℝ)) i j=(torusNatDist n i.1 j.1:ℝ) := by
  change (originalDist ((nativeSlot n).symm i).1 ((nativeSlot n).symm j).1:ℝ)=_
  rw [originalDist_eq]
  simp [nativeSlot]

end XuGap.ActualStationaryReflectedDistance948
end
#print axioms XuGap.ActualStationaryReflectedDistance948.length_turn
#print axioms XuGap.ActualStationaryReflectedDistance948.originalDist_eq
#print axioms XuGap.ActualStationaryReflectedDistance948.reflected_distance
