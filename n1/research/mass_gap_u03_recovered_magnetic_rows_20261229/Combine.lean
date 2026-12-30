import Recovered.Weighted
import Recovered.Recovery
import XuGap.ActualStationaryReflectedJet948

/-! Assemble the two true degrees with one torus exponent. -/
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
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualStationaryReflectedPair948 XuGap.ActualStationaryReflectedPairReality948
open XuGap.ActualNativeQuaternionicMatrix
variable {K J : Op n} {N : ℕ} {π₀ : Caps} {H : Tower N π₀}
variable {W C : ℝ} {p : PatchChoice}
open XuGap.ActualStationaryReflectedJet948 (push_add)

theorem weighted_add (hc : 0 ≤ c) (h : bounds K c a) (g : bounds J c b) :
    bounds (K+J) c (a+b) := by
  have hw (i j) : 0 ≤ stationaryWeight n c i j :=
    zero_le_one.trans (torusWeight_ge _ _ hc _ _)
  rw [bounds,push_add]
  refine ⟨row_add _ hw _ _ _ _ h.1 g.1,?_⟩
  intro j
  have t (i) := mul_le_mul_of_nonneg_left
    (norm_add_le (pushMatrix K i j) (pushMatrix J i j)) (hw i j)
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => t i)).trans ?_
  simp only [mul_add,Finset.sum_add_distrib]
  exact add_le_add (h.2 j) (g.2 j)

theorem weighted_raise (h : bounds K c a) (u : a ≤ b) : bounds K c b :=
  ⟨fun i => (h.1 i).trans u,fun j => (h.2 j).trans u⟩

def combine (h : jReal pairPhysical K) (hw : 0 ≤ W) (hc : 0 ≤ c)
    (hr : c ≤ nativeRate) (g : bounds K c (W*(n:ℝ)⁻¹^2)) :
    Stationary (pushMatrix K) W :=
  ⟨c,hc,hr,hw,reflected_real K h,g.1,g.2⟩

def historyPrice (s : Selection) (d : Caps) := (d.first+d.second)*fibrePrice*markPrice s

theorem history_nonneg (s : Selection) (d : Caps) : 0 ≤ historyPrice s d :=
  mul_nonneg (mul_nonneg (add_nonneg d.h1.le d.h2.le) fibre_pos.le) (mark_pos _).le

theorem history_cost (s : Selection) (H : Tower N π₀) (n : ℕ) :
    H.f.mass N * unitPrice s n + H.g.mass N * unitPrice s n ≤
      historyPrice s π₀ * (n:ℝ)⁻¹^2 := by
  rw [← add_mul,historyPrice,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_right (add_le_add (recovered H).1 (recovered H).2.1)
    (price_nonneg _ _)

#print axioms XuGap.MagneticGrid.Recovered.weighted_add
#print axioms XuGap.MagneticGrid.Recovered.weighted_raise
#print axioms XuGap.MagneticGrid.Recovered.combine
#print axioms XuGap.MagneticGrid.Recovered.historyPrice
#print axioms XuGap.MagneticGrid.Recovered.history_nonneg
#print axioms XuGap.MagneticGrid.Recovered.history_cost

end XuGap.MagneticGrid.Recovered
end
