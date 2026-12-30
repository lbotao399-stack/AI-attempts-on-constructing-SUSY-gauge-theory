import Recovered.Powered
import Recovered.Compensated

/-! One measured field controls the graph, its second degree and the extensive scalar together. -/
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

structure Support (Z : Couple H n) (a : ℝ) : Prop where
  pos : 0 < a
  first : a ≤ H.f.a N
  second : a ≤ H.g.a N
  scalar : a ≤ H.s.a N
  dist1 : span Z.one
  dist2 : span Z.two
  length1 : intrinsicLengths (H.f.term N) Z.one.mark
  length2 : intrinsicLengths (H.g.term N) Z.two.mark

def exponent (a : ℝ) := min (a/4) nativeRate

theorem positive_exponent (h : 0 < a) : 0 < exponent a :=
  lt_min (by positivity) native_positive

theorem cost_exponent (a : ℝ) : 4 * exponent a ≤ a := by
  linarith only [show exponent a ≤ a/4 from min_le_left _ _]

omit [NeZero n] in
theorem increase_price (h : coversTwo n a u) (v : a ≤ b) : coversTwo n b u := by
  have p : rootedWeight a (2*(n:ℝ)) ≤ rootedWeight b (2*(n:ℝ)) := by
    unfold rootedWeight
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right v (by positivity))) (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_right p (sq_nonneg _))

theorem supports (d : Support Z a) (t : coversTwo n a u) :
    Controls Z.one (exponent a) u ∧ Controls Z.two (exponent a) u :=
  ⟨⟨d.length1,d.dist1,d.pos.le.trans d.first,(positive_exponent d.pos).le,
    (cost_exponent _).trans d.first,Or.inl rfl,increase_price t d.first⟩,
   ⟨d.length2,d.dist2,d.pos.le.trans d.second,(positive_exponent d.pos).le,
    (cost_exponent _).trans d.second,Or.inr rfl,increase_price t d.second⟩⟩

def support_carries (d : Support Z a) (h : window n 1 a) : Carries Z (exponent a) :=
  ⟨min_le_right _ _,full d.dist1 (positive_exponent d.pos).le ((cost_exponent _).trans d.first)
    (window_raise h d.first) d.length1,
   full d.dist2 (positive_exponent d.pos).le ((cost_exponent _).trans d.second)
    (window_raise (second_window d.pos.le h) d.second) d.length2⟩

def estimated (Z : Couple H n) (R : Scalar (H.s.term N) n) (A : Config n) (c u : ℝ) : Prop :=
  absolute Z A ∧ bounds (Z.read A) c (sharpCost π₀ u) ∧
    bounds (Z.two.read A) c (π₀.second * (fibrePrice*u^2)) ∧
    stable R A ((n:ℝ)^4*(π₀.scalar*u^2))

theorem joint_estimate (f : small A u) (d : Support Z a) (v : R.paired) (t : coversTwo n a u) :
    estimated Z R A (exponent a) u := by
  obtain ⟨e,g⟩ := supports d t
  obtain ⟨p,q,r⟩ := full_cost f e g
  exact ⟨p,q,r,paid_scalar R v (d.pos.le.trans d.scalar) f (increase_price t d.scalar)⟩

#print axioms XuGap.MagneticGrid.Recovered.Support
#print axioms XuGap.MagneticGrid.Recovered.exponent
#print axioms XuGap.MagneticGrid.Recovered.positive_exponent
#print axioms XuGap.MagneticGrid.Recovered.cost_exponent
#print axioms XuGap.MagneticGrid.Recovered.increase_price
#print axioms XuGap.MagneticGrid.Recovered.supports
#print axioms XuGap.MagneticGrid.Recovered.support_carries
#print axioms XuGap.MagneticGrid.Recovered.estimated
#print axioms XuGap.MagneticGrid.Recovered.joint_estimate

end XuGap.MagneticGrid.Recovered
end
