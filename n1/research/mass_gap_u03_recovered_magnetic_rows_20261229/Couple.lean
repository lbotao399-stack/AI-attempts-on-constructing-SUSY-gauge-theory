import Recovered.Combine

/-! Keep the three prices and the two physical reads on exactly one tower. -/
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

structure Couple (H : Tower N π₀) (n : ℕ) where
  one : BlockMap (H.f.term N) n
  two : BlockMap (H.g.term N) n

def Couple.read (Z : Couple H n) (A : Config n) : Op n := Z.one.read A + Z.two.read A

def Couple.labels (Z : Couple H n) := paired Z.one.family ∧ paired Z.two.family

structure Carries (Z : Couple H n) (c : ℝ) where
  lim : c ≤ nativeRate
  one : Reserve Z.one c
  two : Reserve Z.two c

variable {Z : Couple H n}

theorem real_reading (h : Z.labels) : jReal pairPhysical (Z.read A) :=
  jReal_add _ _ _ (paired_eval h.1 (mark_real A Z.one.mark))
    (paired_eval h.2 (mark_real A Z.two.mark))

def absolute (Z : Couple H n) (A : Config n) : Prop :=
  Z.one.family.absRead (sample A Z.one.mark) ∧ Z.two.family.absRead (sample A Z.two.mark)

theorem weighted_reading (z : Carries Z c)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    absolute Z A ∧ bounds (Z.read A) c (historyPrice s π₀ * (n:ℝ)⁻¹^2) := by
  obtain ⟨u,h⟩ := weighted z.one q
  obtain ⟨v,g⟩ := weighted z.two q
  exact ⟨⟨u,v⟩,weighted_raise (weighted_add z.one.hc h g) (history_cost s H n)⟩

def towerStationary (h : jReal pairPhysical (Z.read A)) (z : Carries Z c)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    Stationary (pushMatrix (Z.read A)) (historyPrice s π₀) :=
  combine h (history_nonneg _ _) z.one.hc z.lim (weighted_reading z q).2

#print axioms XuGap.MagneticGrid.Recovered.Couple
#print axioms XuGap.MagneticGrid.Recovered.Couple.read
#print axioms XuGap.MagneticGrid.Recovered.Couple.labels
#print axioms XuGap.MagneticGrid.Recovered.Carries
#print axioms XuGap.MagneticGrid.Recovered.real_reading
#print axioms XuGap.MagneticGrid.Recovered.absolute
#print axioms XuGap.MagneticGrid.Recovered.weighted_reading
#print axioms XuGap.MagneticGrid.Recovered.towerStationary

end XuGap.MagneticGrid.Recovered
end
