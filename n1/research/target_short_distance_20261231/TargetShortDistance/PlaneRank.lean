import TargetShortDistance.ChargeWick

/-! Both chiral directions have nonzero norm at the reflected pair of centres. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

open Matrix
open scoped ComplexOrder

set_option simprocs false in
theorem temporal_entries :
    temporal = !![0,0,0,1; 0,0,-1,0; 0,-1,0,0; 1,0,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [temporal,gamma,chargeConj,Matrix.mul_apply,Fin.sum_univ_four,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply]

theorem plane_entry (c : ℂ) (i k : Fin 2) : spot (freePlane c) (i,k) =
    if i = k then 12 * (c / 8)^2 else 0 := by
  change bilinearWick (propagator c (flip base) base) (leftChiral i) (rightChiral k) = _
  rw [bilinear_formula,exchange]
  simp_rw [spot_prop]
  fin_cases i <;> fin_cases k <;>
    norm_num [-Matrix.cons_val,leftChiral,rightChiral,firstSpin,nextSpin,chirality,
      temporal_entries,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] <;> ring

theorem gram_diagonal (c : ℝ) : gram (spot (freePlane c)) =
    Matrix.diagonal (fun _ : Fin 2 => ((12 * (c / 8)^2 : ℝ) : ℂ)) := by
  ext i k
  rw [gram,Matrix.of_apply,Matrix.diagonal_apply,plane_entry]
  push_cast
  rfl

theorem gram_positive {c : ℝ} (h : c ≠ 0) : (gram (spot (freePlane c))).PosDef := by
  rw [gram_diagonal]
  apply Matrix.PosDef.diagonal
  intro _
  exact Complex.zero_lt_real.mpr (by positivity)

theorem actual_rank {c : ℝ} (h : c ≠ 0) {s : Scales} (a : Running s) :
    ∀ᶠ p in atTop, contraction a.limitRow (average2 (freePlane c) p) ≠ 0 :=
  narrow_rank (plane_regular c) (gram_positive h) a.nonzero

end
end TargetReconstruction.ShortTest
