import TargetProductReadings.Parity
import TargetProductReadings.BareSlots

/-! A parity-preserving mixing row has the same global sign as its source. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {N : ℕ+} {c : SU2 → ℝ} {k : ℕ}

theorem grade_eq {i j : Paper.Field} (h : i.fermionic ↔ j.fermionic) :
    gradeSign i = gradeSign j := by
  cases i <;> cases j <;> simp_all [Paper.Field.fermionic,gradeSign]

theorem flip_field (x : Lattice N) (U : GaugeField (N*2)) (l : Paper.Field) :
    flipGrass N (latticeField x U l) = gradeSign l • latticeField x U l := by
  cases l with
  | bilinear u =>
    simp only [latticeField,gradeSign,one_smul,map_sub,map_sum,map_smul,map_mul,flip_generator,
      neg_mul_neg,map_nsmul,map_one]
  | strength ρ σ α =>
    simp [latticeField,gradeSign,flip_generator,Finset.sum_neg_distrib]

theorem flip_marked {Z : Matrix Paper.Field Paper.Field ℂ}
    (h : ∀ i j, ¬ (i.fermionic ↔ j.fermionic) → Z i j = 0)
    (x : Lattice N) (U : GaugeField (N*2)) (l : Paper.Field) :
    flipGrass N (marked Z l x U) = gradeSign l • marked Z l x U := by
  simp only [marked,map_sum,map_smul,flip_field,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases he : l.fermionic ↔ j.fermionic
  · rw [grade_eq he,smul_comm]
  · rw [h l j he,zero_smul,zero_smul,smul_zero]

theorem flip_smear {Z : Matrix Paper.Field Paper.Field ℂ}
    (h : ∀ i j, ¬ (i.fermionic ↔ j.fermionic) → Z i j = 0)
    (a : ℝ) (l : Paper.Field) (f : Space → ℂ) (U : GaugeField (N*2)) :
    flipGrass N (smear (N := N) a Z l f U) = gradeSign l • smear (N := N) a Z l f U := by
  simp only [smear,map_sum,map_smul,flip_marked h,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

end
end TargetReconstruction.UniformOrder
