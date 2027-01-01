import TargetProductReadings.Centered

/-! One physical period, signed by field parity. Large periods suppress all nonzero images on a compact test. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {N : ℕ+} {c : SU2 → ℝ} {k : ℕ}

abbrev Winding := Fin 4 → ℤ

def paritySign (l : Paper.Field) (n : Winding) : ℂ := by
  classical
  exact if l.fermionic then (-1 : ℂ) ^ (∑ i, n i) else 1

theorem sign_zero (l : Paper.Field) : paritySign l 0 = 1 := by
  classical
  simp [paritySign]

theorem sign_add (l : Paper.Field) (m n : Winding) :
    paritySign l (m + n) = paritySign l m * paritySign l n := by
  classical
  by_cases hl : l.fermionic
  · simp [paritySign,hl,Finset.sum_add_distrib,zpow_add₀]
  · simp [paritySign,hl]

def coverRead (d : ℝ) (l : Paper.Field) (f : Space → ℂ) (y : Space) : ℂ :=
  ∑' n : Winding, paritySign l n * f (moveBy d n y)

theorem move_zero (d : ℝ) (y : Space) : moveBy d 0 y = y := by
  ext i
  simp [moveBy]

theorem one_copy {a : ℝ} (ha : 0 < a) (l : Paper.Field) (f : Space → ℂ)
    (x : Lattice N) (h : ∀ y ∈ tsupport f, ‖y‖ < (N : ℝ) * a / 2) :
    coverRead ((N:ℝ)*a) l f (position a x) = f (position a x) := by
  unfold coverRead
  rw [tsum_eq_single (0 : Winding)]
  · rw [sign_zero,one_mul,move_zero]
  intro n hn
  have hz := image_eq_zero_of_notMem_tsupport (f := f)
    (fun hy => (nonzero_shift ha x hn).not_gt (h _ hy))
  rw [hz,mul_zero]

end
end TargetReconstruction.UniformOrder
