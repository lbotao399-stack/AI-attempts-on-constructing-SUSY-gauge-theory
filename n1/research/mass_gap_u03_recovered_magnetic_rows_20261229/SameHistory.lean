import Recovered.Coherent

/-! One retained tower on both patches. The flat field can be chosen after the magnetic links. -/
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
variable {Z : Couple H n} {ε : ℝ}
open XuGap.ActualMagneticGraphProjector
variable {u : ℝ}
variable {R : Scalar (H.s.term N) n} {M : Type} {E : Chart n M} {V : Data E A}

def both (Z : Couple H n) (R : Scalar (H.s.term N) n) (s : Selection) (a : ℝ)
    (A : Config n) : Prop :=
  estimated Z R A (exponent a) (measured s n) ∧ stable R A (π₀.scalar * markPrice s ^ 2) ∧
    ∀ r, 0 ≤ r → ∀ U ∈ patch (1 : Config n) r,
      estimated Z R U (exponent a) (perMark n a (4*r))

theorem constant_patch (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (d : Support Z a) (v : R.paired) (h : doubleWindow n a) : both Z R s a A := by
  have p := perMark_covers n a (measured s n)
  have e : perMark n a (measured s n) = measured s n := exact_price h (le_max_right _ _)
  rw [e] at p
  have t := joint_estimate (magnetic_small q) d v p
  refine ⟨t,?_,?_⟩
  · have b := t.2.2.2
    rw [cancel_four] at b
    exact b
  intro r hr U y
  exact joint_estimate ((vacuum_small hr y).raise (le_max_left _ _)) d v
    (perMark_covers n a (4*r))

theorem positive_flat (d : Support Z a) (v : R.paired)
    (h : doubleWindow n a) (q : A ∈ patch 1 ((n:ℝ)⁻¹^2)) :
    estimated Z R A (exponent a) (4*(n:ℝ)⁻¹^2) ∧ stable R A (π₀.scalar*4^2) := by
  have p := perMark_covers n a (4*(n:ℝ)⁻¹^2)
  rw [exact_price h (by norm_num : (1:ℝ) ≤ 4)] at p
  have t := joint_estimate (vacuum_small (sq_nonneg _) q) d v p
  exact ⟨t,by simpa only [cancel_four] using t.2.2.2⟩

#print axioms XuGap.MagneticGrid.Recovered.both
#print axioms XuGap.MagneticGrid.Recovered.constant_patch
#print axioms XuGap.MagneticGrid.Recovered.positive_flat

end XuGap.MagneticGrid.Recovered
end
