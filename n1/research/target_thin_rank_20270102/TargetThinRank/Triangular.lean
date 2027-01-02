import TargetThinRank.Frame

/-! Explicit inverse bound by descending deletion of the largest occupied row. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {ν : ℕ}

def firstRows (s : Finset (Fin ν)) : Prop := ∀ j ∈ s, ∀ i, i < j → i ∈ s

theorem prefix_estimate {a : Fin ν → ℝ} {B D : ℝ} (pos : 0 ≤ B)
    (ha : ∀ j, a j ≤ B * (D + ∑ i ∈ Finset.Iio j, a i))
    (s : Finset (Fin ν)) (hs : firstRows s) :
    D + ∑ i ∈ s, a i ≤ (1+B)^s.card * D := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert j s lt ih =>
    have e : Finset.Iio j = s := by
      ext i
      rw [Finset.mem_Iio]
      exact ⟨fun h => (Finset.mem_insert.mp
        (hs j (Finset.mem_insert_self ..) i h)).resolve_left (ne_of_lt h),lt i⟩
    have t : firstRows s := by
      rw [← e]
      exact fun i hi k h => Finset.mem_Iio.mpr (h.trans (Finset.mem_Iio.mp hi))
    have z := ha j
    rw [e] at z
    have n : j ∉ s := fun h => lt_irrefl j (lt j h)
    rw [Finset.sum_insert n,Finset.card_insert_of_notMem n,pow_succ']
    linarith only [z, mul_le_mul_of_nonneg_left (ih t) (show 0 ≤ 1+B by positivity)]

theorem all_rows {a : Fin ν → ℂ} {B D : ℝ} (pos : 0 ≤ B) (d : 0 ≤ D)
    (ha : ∀ j, ‖a j‖ ≤ B * (D + ∑ i ∈ Finset.Iio j, ‖a i‖)) :
    ‖a‖ ≤ (1+B)^ν * D := by
  have h := prefix_estimate pos ha Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  rw [Finset.card_univ,Fintype.card_fin] at h
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  exact (Finset.single_le_sum (f := fun i => ‖a i‖) (fun i _ => norm_nonneg _)
    (Finset.mem_univ j)).trans ((le_add_of_nonneg_left d).trans h)

end
end TargetThinRank

#print axioms TargetThinRank.firstRows
#print axioms TargetThinRank.prefix_estimate
#print axioms TargetThinRank.all_rows
