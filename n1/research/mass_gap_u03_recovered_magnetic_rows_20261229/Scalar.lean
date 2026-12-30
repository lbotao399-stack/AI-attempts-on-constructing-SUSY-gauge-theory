import Recovered.Term

/-! The genuine two-mark scalar, with a single anchor at each site and all secondary labels retained. -/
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

structure Scalar (S : RootedRoster 2 a) (n : ℕ) where
  sites : Site n ≃ S.X
  mark : S.M → LoopSlot n
  lengths : intrinsicLengths S mark

variable {R : Scalar S n}

def Scalar.root (R : Scalar S n) (A : Config n) (x : Site n) : ℂ :=
  letI := S.finite
  ∑ y, S.F.read (sample A R.mark) (R.sites x) y

def Scalar.action (R : Scalar S n) (A : Config n) := ∑ x, R.root A x

theorem scalar_column (R : Scalar S n) (d : small A u) (ha : 0 ≤ a)
    (h : coversTwo n a u) (x y : S.X) :
    Summable (fun l => ‖eval (sample A R.mark) (S.F.coefficient x y l) (S.F.marks x y l)‖) ∧
    ‖S.F.read (sample A R.mark) x y‖ ≤
      (∑' l, cost S.F S.d S.ρ a x y l) * u^2 := by
  have w (l) : ‖eval (sample A R.mark) (S.F.coefficient x y l) (S.F.marks x y l)‖ ≤
      cost S.F S.d S.ρ a x y l * u^2 := by
    rw [eval,norm_mul]
    simpa only [Real.exp_zero,one_mul] using power_term d ha h R.lengths
      (Or.inr rfl) x y l (mul_nonneg ha (S.d_nonneg x y))
  have t := (S.hsum x y).mul_right (u^2)
  have f := Summable.of_nonneg_of_le (fun l => norm_nonneg _) w t
  refine ⟨f,?_⟩
  rw [← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm f).trans (f.tsum_le_tsum w t)

theorem scalar_root (R : Scalar S n) (d : small A u) (ha : 0 ≤ a)
    (h : coversTwo n a u) (x : Site n) : ‖R.root A x‖ ≤ S.mass * u^2 := by
  letI := S.finite
  have b := roster_budget S
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun y _ => (scalar_column R d ha h (R.sites x) y).2)).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (b.2.1 _) (sq_nonneg _)

theorem scalar_bound (R : Scalar S n) (d : small A u) (ha : 0 ≤ a)
    (h : coversTwo n a u) :
    S.F.absRead (sample A R.mark) ∧ ‖R.action A‖ ≤ (n:ℝ)^4 * (S.mass * u^2) := by
  refine ⟨fun x y => (scalar_column R d ha h x y).1,?_⟩
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun x _ => scalar_root R d ha h x)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    show Fintype.card (Site n) = n^4 by simp [Site]; ring,Nat.cast_pow]

#print axioms XuGap.MagneticGrid.Recovered.Scalar
#print axioms XuGap.MagneticGrid.Recovered.Scalar.root
#print axioms XuGap.MagneticGrid.Recovered.Scalar.action
#print axioms XuGap.MagneticGrid.Recovered.scalar_column
#print axioms XuGap.MagneticGrid.Recovered.scalar_root
#print axioms XuGap.MagneticGrid.Recovered.scalar_bound

end XuGap.MagneticGrid.Recovered
end
