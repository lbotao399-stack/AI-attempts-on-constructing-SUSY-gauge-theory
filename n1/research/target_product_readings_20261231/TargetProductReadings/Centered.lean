import TargetUniformOrder.Regulator

/-! Every physical coordinate lies in the centered fundamental box, including the even-period tie. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {N : ℕ+} {c : SU2 → ℝ} {k : ℕ}

theorem centered_coord {a : ℝ} (ha : 0 < a) (x : Lattice N) (i : Fin 4) :
    |position a x i| ≤ (N : ℝ) * a / 2 := by
  obtain ⟨_,hl,hr⟩ := (ZMod.valMinAbs_spec (x i) _).mp rfl
  change |a * ((x i).valMinAbs : ℝ)| ≤ _
  rw [abs_mul,abs_of_pos ha]
  have h₁ : -(N : ℝ) < ((x i).valMinAbs : ℝ) * 2 := by exact_mod_cast hl
  have h₂ : ((x i).valMinAbs : ℝ) * 2 ≤ (N : ℝ) := by exact_mod_cast hr
  have he : |((x i).valMinAbs : ℝ)| ≤ (N : ℝ)/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  exact (mul_le_mul_of_nonneg_left he ha.le).trans_eq (by ring)

def moveBy (d : ℝ) (n : Fin 4 → ℤ) (y : Space) : Space :=
  WithLp.toLp 2 fun i => y i + d * (n i : ℝ)

theorem nonzero_shift {a : ℝ} (ha : 0 < a) (x : Lattice N) {n : Fin 4 → ℤ} (hn : n ≠ 0) :
    (N : ℝ) * a / 2 ≤ ‖moveBy ((N : ℝ)*a) n (position a x)‖ := by
  obtain ⟨i,hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  have hd : 0 ≤ (N:ℝ) * a := by positivity
  have hz : (1:ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have h := mul_le_mul_of_nonneg_left hz hd
  rw [mul_one,← abs_of_nonneg hd,← abs_mul] at h
  rw [abs_of_nonneg hd] at h
  apply le_trans _ (PiLp.norm_apply_le _ i)
  rw [Real.norm_eq_abs]
  change _ ≤ |position a x i + (N : ℝ) * a * (n i : ℝ)|
  have hh := abs_add_le (-(position a x i)) (position a x i + (N : ℝ) * a * (n i : ℝ))
  rw [neg_add_cancel_left,abs_neg] at hh
  linarith [centered_coord ha x i]

end
end TargetReconstruction.UniformOrder
