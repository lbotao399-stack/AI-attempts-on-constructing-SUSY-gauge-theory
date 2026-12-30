import Recovered.Primitive
import XuGap.ActualStationaryCompleteBudgetRead948

/-! Physical mark geometry and the occurrence of the degree-zero coefficients. -/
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
open XuGap.ActualStationaryGeneratedJetRoster948
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryCompleteGraphBudget948
open XuGap.ActualStationaryCompleteBudgetRead948
variable {M L : Type}

structure Chart (n : ℕ) (M : Type) where
  d : Slot n → Slot n → ℝ
  ρ : Slot n → M → ℝ
  mark : M → LoopSlot n
  hd : ∀ x y, 0 ≤ d x y
  hp : ∀ x m, 0 ≤ ρ x m
  length : ∀ x m, (mark m).long = true → (n:ℝ) ≤ ρ x m

def measured (s : Selection) (n : ℕ) := markPrice s * (n:ℝ)⁻¹^2

theorem measured_nonneg (s : Selection) (n : ℕ) : 0 ≤ measured s n :=
  mul_nonneg (mark_pos _).le (sq_nonneg _)

theorem measure_ready (h : 2 * markPrice s ≤ n) : measured s n ≤ 1 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  rw [measured,inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity),one_mul]
  nlinarith only [h,hn]

omit [NeZero n] in
theorem second_window (ha : 0 ≤ a) (h : window n 1 a) : window n 2 a :=
  le_trans h (rootedWeight_mono a _ _ ha (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num : ((1:ℕ):ℝ) ≤ ((2:ℕ):ℝ)) (by positivity)))

theorem unmarked (E : Chart n M) (A : Config n) (ha : 0 ≤ a)
    {F : Family (Slot n) M L k} (g : budget F E.d E.ρ a b) :
    edges (F.read (sample A E.mark)) b := by
  have p (i j : Slot n) (l : L) :
      ‖eval (sample A E.mark) (F.coefficient i j l) (F.marks i j l)‖ ≤
        cost F E.d E.ρ a i j l := by
    rw [eval,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (sample_unit _ _ _)).trans
      (le_mul_of_one_le_left (norm_nonneg _) (unit_pays ha
        (completeRadius_nonneg _ _ E.hd E.hp i j _)))
  have t (i j : Slot n) : ‖F.read (sample A E.mark) i j‖ ≤
      ∑' l, cost F E.d E.ρ a i j l := by
    have u := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (p i j) (g.1 i j)
    exact (norm_tsum_le_tsum_norm u).trans (u.tsum_le_tsum (p i j) (g.1 i j))
  exact ⟨fun i => (Finset.sum_le_sum (fun j _ => t i j)).trans (g.2.1 i),
    fun j => (Finset.sum_le_sum (fun i _ => t i j)).trans (g.2.2 j)⟩

#print axioms XuGap.MagneticGrid.Recovered.Chart
#print axioms XuGap.MagneticGrid.Recovered.measured
#print axioms XuGap.MagneticGrid.Recovered.measured_nonneg
#print axioms XuGap.MagneticGrid.Recovered.measure_ready
#print axioms XuGap.MagneticGrid.Recovered.second_window
#print axioms XuGap.MagneticGrid.Recovered.unmarked

end XuGap.MagneticGrid.Recovered
end
