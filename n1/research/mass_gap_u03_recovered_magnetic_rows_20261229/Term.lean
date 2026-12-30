import Recovered.Power
import Recovered.Slots

/-! Separate the root distance and all mark lengths in the original additive radius. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Op Slot)
variable {n k : ℕ} [NeZero n] {a b r t u : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryCompleteRosterHistory948
variable {T : RootedRoster k a} {z : T.M → LoopSlot n}

def intrinsicLengths (T : RootedRoster k a) (z : T.M → LoopSlot n) :=
  ∀ x m, (z m).long = true → (n:ℝ) ≤ T.ρ x m

theorem absorb (h : r ≤ a*t) (ht : 0 ≤ t) (hb : 0 ≤ b) :
    Real.exp r * rootedWeight a b ≤ rootedWeight a (t+b) := by
  rw [rootedWeight,rootedWeight,mul_left_comm,← Real.exp_add,mul_add]
  exact mul_le_mul (by linarith only [ht]) (Real.exp_le_exp.mpr (by linarith only [h]))
    (Real.exp_nonneg _) (by positivity)

theorem power_term (d : small A u) (ha : 0 ≤ a) (h : coversTwo n a u)
    (w : intrinsicLengths T z) (hk : k = 1 ∨ k = 2)
    (x y : T.X) (l : T.L) (e : r ≤ a * T.d x y) :
    Real.exp r * ‖T.F.coefficient x y l‖ *
      ‖((T.F.marks x y l).map (sample A z)).prod‖ ≤ cost T.F T.d T.ρ a x y l * u^k := by
  have p := word_power d ha h (T.ρ_nonneg x) (w x) _ (T.F.degree x y l) hk
  have b : 0 ≤ ((T.F.marks x y l).map (T.ρ x)).sum := by
    apply List.sum_nonneg
    intro t g
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp g
    exact T.ρ_nonneg _ _
  refine (mul_le_mul_of_nonneg_left p (by positivity)).trans ?_
  rw [mul_comm (Real.exp r),mul_assoc,cost,
    mul_comm (rootedWeight a (completeRadius T.d T.ρ x y (T.F.marks x y l))),
    mul_assoc,← mul_assoc (Real.exp r)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (absorb e (T.d_nonneg x y) b) (pow_nonneg d.1 k))
    (norm_nonneg (T.F.coefficient x y l))

#print axioms XuGap.MagneticGrid.Recovered.intrinsicLengths
#print axioms XuGap.MagneticGrid.Recovered.absorb
#print axioms XuGap.MagneticGrid.Recovered.power_term

end XuGap.MagneticGrid.Recovered
end
