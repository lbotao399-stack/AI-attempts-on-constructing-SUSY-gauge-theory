import Recovered.Transport
import SampledBand

/-! Charge the endpoint displacement at its actual torus distance in the reflected chart. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryCompleteRosterHistory948
open XuGap.ActualStationaryCompleteCanonicalMass948
variable {T : RootedRoster k a}
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualFiniteSU2OverlapU01 (Site)
variable {P : BlockMap T n}

open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativeTorusWeight (torusWeight torusWeight_ge torusNatDist torusShift
  torusNatDist_le indexNatLength)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualMagneticGraphBound
open XuGap.ActualNativePhysicalSignDefect (nativeRate)
variable {c : ℝ}

def distance (x y : Site n) : ℝ := torusNatDist n (neutralSite n x) (neutralSite n y)
def weight (c : ℝ) (x y : Site n) := torusWeight n c (neutralSite n x) (neutralSite n y)

theorem weight_one (hc : 0 ≤ c) (x y : Site n) : 1 ≤ weight c x y :=
  torusWeight_ge _ _ hc _ _

def span (P : BlockMap T n) : Prop :=
  ∀ x y, distance x y ≤ 4*T.d (P.sites x) (P.sites y)

def lifted (P : BlockMap T n) : Prop :=
  ∀ x y, ∃ z : Index, torusShift n (neutralSite n x) z = neutralSite n y ∧
    ∀ j, ((z j).natAbs:ℝ) ≤ T.d (P.sites x) (P.sites y)

theorem lifted_span (h : lifted P) : span P := by
  intro x y
  obtain ⟨z,e,v⟩ := h x y
  refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr (torusNatDist_le n _ _ z e)) ?_
  rw [indexNatLength,Fin.sum_univ_four]
  push_cast
  linarith only [v 0,v 1,v 2,v 3]

theorem weight_pull (c : ℝ) (i j : Slot n) :
    pullWeight (stationaryWeight n c) i j = weight c i.1 j.1 := rfl

theorem native_positive : 0 < nativeRate := by
  unfold nativeRate
  exact div_pos XuGap.ActualNativeGlobalBand.globalWidth_pos (by norm_num)

#print axioms XuGap.MagneticGrid.Recovered.distance
#print axioms XuGap.MagneticGrid.Recovered.weight
#print axioms XuGap.MagneticGrid.Recovered.weight_one
#print axioms XuGap.MagneticGrid.Recovered.span
#print axioms XuGap.MagneticGrid.Recovered.lifted
#print axioms XuGap.MagneticGrid.Recovered.lifted_span
#print axioms XuGap.MagneticGrid.Recovered.weight_pull
#print axioms XuGap.MagneticGrid.Recovered.native_positive

end XuGap.MagneticGrid.Recovered
end
