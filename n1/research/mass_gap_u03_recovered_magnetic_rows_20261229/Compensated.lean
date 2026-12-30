import Recovered.ScalarReality
import Recovered.Recovery

/-! Cancel the entire site count before exponentiating the stationary scalar. No vacuum floor enters. -/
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
variable {S : RootedRoster 2 a}
variable {R : Scalar S n}
variable {N : ℕ} {π₀ : Caps} {H : Tower N π₀}

def stable (R : Scalar S n) (A : Config n) (C : ℝ) : Prop :=
  S.F.absRead (sample A R.mark) ∧ ‖R.action A‖ ≤ C ∧
    Complex.exp (-R.action A) = (Real.exp (-(R.action A).re):ℂ) ∧
    Real.exp (-C) ≤ (Complex.exp (-R.action A)).re ∧
    (Complex.exp (-R.action A)).re ≤ Real.exp C

theorem stable_of_bound (h : R.paired) (f : S.F.absRead (sample A R.mark))
    (g : ‖R.action A‖ ≤ t) : stable R A t := by
  have e := (Complex.abs_re_le_norm _).trans g
  have v := (scalar_positive h A).1
  refine ⟨f,g,v,?_⟩
  rw [v,Complex.ofReal_re,Real.exp_le_exp,Real.exp_le_exp]
  exact abs_le.mp (by rwa [abs_neg])

theorem paid_scalar (R : Scalar (H.s.term N) n) (v : R.paired)
    (ha : 0 ≤ H.s.a N) (d : small A u) (h : coversTwo n (H.s.a N) u) :
    stable R A ((n:ℝ)^4*(π₀.scalar*u^2)) := by
  obtain ⟨j,f⟩ := scalar_bound R d ha h
  exact stable_of_bound v j (f.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (recovered H).2.2 (sq_nonneg _)) (by positivity)))

theorem cancel_four (n : ℕ) [NeZero n] (B t : ℝ) :
    (n:ℝ)^4 * (B * (t * (n:ℝ)⁻¹^2)^2) = B*t^2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  field_simp
  ring

theorem stable_both (R : Scalar (H.s.term N) n) (v : R.paired)
    (ha : 0 ≤ H.s.a N) (h : doubleWindow n (H.s.a N))
    (r1 : 1 ≤ r) (d : small A (r*(n:ℝ)⁻¹^2)) : stable R A (π₀.scalar*r^2) := by
  have b := perMark_covers n (H.s.a N) (r*(n:ℝ)⁻¹^2)
  rw [exact_price h r1] at b
  simpa only [cancel_four] using paid_scalar R v ha d b

theorem vacuum_scalar (R : Scalar (H.s.term N) n) (v : R.paired)
    (ha : 0 ≤ H.s.a N) (hr : 0 ≤ r) (q : A ∈ patch 1 r) :
    stable R A ((n:ℝ)^4 * (π₀.scalar * (perMark n (H.s.a N) (4*r))^2)) :=
  paid_scalar R v ha ((vacuum_small hr q).raise (le_max_left _ _)) (perMark_covers _ _ _)

#print axioms XuGap.MagneticGrid.Recovered.stable
#print axioms XuGap.MagneticGrid.Recovered.stable_of_bound
#print axioms XuGap.MagneticGrid.Recovered.paid_scalar
#print axioms XuGap.MagneticGrid.Recovered.cancel_four
#print axioms XuGap.MagneticGrid.Recovered.stable_both
#print axioms XuGap.MagneticGrid.Recovered.vacuum_scalar

end XuGap.MagneticGrid.Recovered
end
