import SelectedSector.TimeDifference

/-! A reflected current with four positive times. The same real weights act in both slots. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

def pulseWeight : Fin 4 → ℝ := ![4,-6,4,-1]

def pulseTime (h : ℝ) (j : Fin 4) := ((j.val:ℝ)+1)*h

def pulseAt (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∑ j : Fin 4, pulseWeight j * f (x + pulseTime h j)

theorem pulseTime_bounds {h : ℝ} (hh : 0 ≤ h) (j : Fin 4) :
    h ≤ pulseTime h j ∧ pulseTime h j ≤ 4*h := by
  have hj : (j.val:ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
  unfold pulseTime
  constructor
  · simpa using mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ (j.val:ℝ)+1 by simp) hh
  · exact mul_le_mul_of_nonneg_right (by linarith) hh

theorem pulseAt_eq (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    pulseAt h f x = f x - ((fwdDiff h)^[4] f) x := by
  simp [pulseAt,Fin.sum_univ_four,pulseWeight,pulseTime,Function.iterate_succ_apply',fwdDiff,
    show (3 : Fin 4).val = 3 from rfl]
  ring_nf

theorem pulseAt_price {h x B : ℝ} {f : ℝ → ℝ} (p : ∀ j, |f (x + pulseTime h j)| ≤ B) :
    |pulseAt h f x| ≤ 15*B := by
  have w : ∑ j : Fin 4, |pulseWeight j| = 15 := by
    rw [Fin.sum_univ_four]
    change |(4:ℝ)| + |-6| + |4| + |-1| = 15
    norm_num
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← w, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (p j) (abs_nonneg _)

def reflectedPulse (h : ℝ) (f : ℝ → ℝ) := pulseAt h (pulseAt h f) 0

theorem reflectedPulse_eq (h : ℝ) (f : ℝ → ℝ) :
    reflectedPulse h f = ∑ j : Fin 4, ∑ k : Fin 4,
      pulseWeight j * pulseWeight k * f (pulseTime h j + pulseTime h k) := by
  simp only [reflectedPulse,pulseAt,zero_add,Finset.mul_sum,mul_assoc]

theorem reflectedPulse_price {h B : ℝ} {f : ℝ → ℝ} (hh : 0 ≤ h)
    (p : ∀ x ∈ Icc h (8*h), |f x| ≤ B) : |reflectedPulse h f| ≤ 225*B := by
  rw [show 225*B = 15*(15*B) by ring]
  refine pulseAt_price fun j => pulseAt_price fun k => p _ ?_
  obtain ⟨l,r⟩ := pulseTime_bounds hh j
  obtain ⟨s,t⟩ := pulseTime_bounds hh k
  constructor <;> linarith

#print axioms XuGap.SelectedSector.pulseWeight
#print axioms XuGap.SelectedSector.pulseTime
#print axioms XuGap.SelectedSector.pulseAt
#print axioms XuGap.SelectedSector.pulseTime_bounds
#print axioms XuGap.SelectedSector.pulseAt_eq
#print axioms XuGap.SelectedSector.pulseAt_price
#print axioms XuGap.SelectedSector.reflectedPulse
#print axioms XuGap.SelectedSector.reflectedPulse_eq
#print axioms XuGap.SelectedSector.reflectedPulse_price
end XuGap.SelectedSector
