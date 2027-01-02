import Mathlib

/-! The compact Ward test is fixed while time and radius vary.
The positive-time half of its divergence integral is m. Conservation
is used away from time zero only. No value of the current at contact
enters the calculation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

structure CompactFlux (A : ℝ → ℝ) where
  side : ℝ → ℝ
  test : ℝ → ℝ
  slope : ℝ → ℝ
  plateau : ∀ t ∈ Icc (0:ℝ) (1/2), test t = 1 ∧ slope t = 0
  stop : test 1 = 0
  diff : ∀ t ∈ Ioc (0:ℝ) 1, HasDerivAt test (slope t) t
  conservation : ∀ t ∈ Ioc (0:ℝ) 1, HasDerivAt A (side t) t
  integrable : IntervalIntegrable (fun t => slope t*A t + test t*side t) volume 0 1

variable {A : ℝ → ℝ} (F : CompactFlux A) {t C : ℝ}

def CompactFlux.flux :=
  ∫ u in (0:ℝ)..1, F.slope u*A u + F.test u*F.side u

theorem CompactFlux.balance (ht : 0 < t) (small : t ≤ 1/2) :
    A t + F.flux = ∫ u in (0:ℝ)..t, F.side u := by
  let f (u : ℝ) := F.slope u*A u + F.test u*F.side u
  have h1 : t ≤ 1 := by linarith
  have lo : IntervalIntegrable f volume 0 t := F.integrable.mono_set (by
    rw [uIcc_of_le ht.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right h1)
  have hi : IntervalIntegrable f volume t 1 := F.integrable.mono_set (by
    rw [uIcc_of_le h1,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left ht.le)
  have upper : (∫ u in t..1, f u) = -A t := by
    have d : ∀ y ∈ uIcc t 1, HasDerivAt (fun u => F.test u*A u) (f y) y := by
      rw [uIcc_of_le h1]
      intro y hy
      have v : y ∈ Ioc (0:ℝ) 1 := ⟨ht.trans_le hy.1,hy.2⟩
      exact (F.diff y v).mul (F.conservation y v)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d hi,F.stop,
      (F.plateau t ⟨ht.le,small⟩).1,one_mul,zero_mul,zero_sub]
  have lower : (∫ u in (0:ℝ)..t, f u) = ∫ u in (0:ℝ)..t, F.side u := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.le]
    intro u hu
    obtain ⟨a,b⟩ := F.plateau u ⟨hu.1,hu.2.trans small⟩
    simp [f,a,b]
  change A t + (∫ u in (0:ℝ)..1, f u) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals lo hi,upper,lower]
  ring

theorem CompactFlux.error (price : ∀ u ∈ Ioc (0:ℝ) (1/2), |F.side u| ≤ C)
    (ht : 0 < t) (small : t ≤ 1/2) : |A t + F.flux| ≤ C*t := by
  rw [F.balance ht small,←Real.norm_eq_abs]
  have u : ∀ x ∈ uIoc 0 t, ‖F.side x‖ ≤ C := by
    rw [uIoc_of_le ht.le]
    intro x hx
    exact price _ ⟨hx.1,hx.2.trans small⟩
  simpa only [sub_zero,abs_of_pos ht] using intervalIntegral.norm_integral_le_of_norm_le_const u

#print axioms XuGap.SelectedSector.CompactFlux
#print axioms XuGap.SelectedSector.CompactFlux.flux
#print axioms XuGap.SelectedSector.CompactFlux.balance
#print axioms XuGap.SelectedSector.CompactFlux.error
end XuGap.SelectedSector
