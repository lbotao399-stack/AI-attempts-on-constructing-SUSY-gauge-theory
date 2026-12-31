import TrialShift.Constant

/-! A signed test can succeed when the estimate using the input tops fails. The signed test is sufficient only. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

namespace TrialShift

variable {n : ℕ} {E : Type*}

namespace Test

theorem reads (n : ℕ) (D : ℝ) :
    (base n D).reads 0 0 4 (fun t => 100+n*D+t) := by
  constructor
  · intro t ht
    change |t| ≤ 64/8
    rw [abs_of_nonneg ht.1]
    linarith [ht.2]
  · intro t ht
    simpa using solved_value n D t ht

theorem paid (n : ℕ) (D : ℝ) :
    (base n D).test (base (n+1) D) 0 4 1 ↔ 399*|1/2-D| + 17/2 ≤ 200 := by
  unfold Sample.test budget
  rw [at_top,at_top,error,error]
  have t : target 0 4 1 = 5/2 := by norm_num [target,mid]
  have u : mid 0 4 = 2 := by norm_num [mid]
  rw [t,u, Nat.cast_add_one,show 100+(n:ℝ)*D+5/2-(100+(n+1)*D+2) = 1/2-D by ring,
    abs_of_pos (by norm_num : (0:ℝ)<5/2), abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor <;> intro h <;> linarith

def matchesAt (n : ℕ) (D : ℝ) : Prop :=
  ∀ x ∈ Icc (1:ℝ) 4, ∃ y ∈ Icc (x-1) x,
    bare (fit n D) 0 x = bare (fit (n+1) D) 0 y

theorem shift_range (n : ℕ) (D : ℝ) : matchesAt n D ↔ D ∈ Icc (0:ℝ) 1 := by
  have e (s : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : bare (fit s D) 0 t = 100+s*D+t := by
    simp only [bare,top,solved_value s D t ht,Complex.ofReal_re,mul_zero,sub_zero]
  constructor
  · intro h
    obtain ⟨y,hy,eq⟩ := h 1 (by constructor <;> norm_num)
    rw [e _ _ (by constructor <;> norm_num), e _ _ (by constructor <;> linarith [hy.1,hy.2]),
      Nat.cast_add_one] at eq
    constructor <;> nlinarith [hy.1,hy.2]
  · intro h x hx
    refine ⟨x-D,⟨by linarith [h.2],by linarith [h.1]⟩,?_⟩
    rw [e _ _ ⟨by linarith [hx.1],hx.2⟩,
      e _ _ (by constructor <;> linarith [hx.1,hx.2,h.1,h.2]), Nat.cast_add_one]
    ring

theorem separation (n : ℕ) :
    (base n (1/2)).test (base (n+1) (1/2)) 0 4 1 ∧
    200 < 400 * ((base n (1/2)).residual (target 0 4 1) +
      (base (n+1) (1/2)).residual (mid 0 4)) ∧
    (matchesAt n 0 ∧ ¬(base n 0).test (base (n+1) 0) 0 4 1) ∧
    (matchesAt n 1 ∧ ¬(base n 1).test (base (n+1) 1) 0 4 1) ∧ ¬ matchesAt n 2 := by
  norm_num [paid,error,target,mid,shift_range,Set.mem_Icc, abs_div]

end Test
end TrialShift

#print axioms TrialShift.Test.reads
#print axioms TrialShift.Test.paid
#print axioms TrialShift.Test.shift_range
#print axioms TrialShift.Test.separation
