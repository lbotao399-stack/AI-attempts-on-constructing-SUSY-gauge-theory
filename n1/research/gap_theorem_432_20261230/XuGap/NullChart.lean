import XuGap.TransferKernel

/-!
# The Pauli null directions on which division is allowed

The contraction is with lower momentum components. For the
ordered Pauli matrices and spinors (1,z), (1,conj z), the
second spatial entry in the direction has a minus sign.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

open scoped ComplexConjugate

def nullChart (z : ℂ) : Momentum :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![1+Complex.normSq z,2*z.re,-2*z.im,1-Complex.normSq z]

theorem nullChart_future (z : ℂ) :
    0 < nullChart z 0 ∧ (nullChart z 0)^2 =
      (nullChart z 1)^2 + (nullChart z 2)^2 + (nullChart z 3)^2 := by
  constructor
  · exact add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg z)
  · change (1+Complex.normSq z)^2 = (2*z.re)^2 + (-2*z.im)^2 + (1-Complex.normSq z)^2
    rw [Complex.normSq_apply]
    ring

theorem nullChart_pair (k : Momentum) (z : ℂ) :
    ⟪k,nullChart z⟫_ℝ = (1+Complex.normSq z)*k 0 + 2*z.re*k 1 +
      -2*z.im*k 2 + (1-Complex.normSq z)*k 3 := by
  rw [PiLp.inner_apply,Fin.sum_univ_four]
  simp only [RCLike.inner_apply,conj_trivial]
  rfl

theorem nullChart_spin (k : Momentum) (z : ℂ) :
    (↑⟪k,nullChart z⟫_ℝ : ℂ) =
      ((k 0:ℂ)+k 3) + ((k 1:ℂ)-Complex.I*k 2)*conj z +
      z*((k 1:ℂ)+Complex.I*k 2) + z*((k 0:ℂ)-k 3)*conj z := by
  rw [nullChart_pair,Complex.normSq_apply]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem nullChart_open (k : Momentum) : IsOpen {z : ℂ | ⟪k,nullChart z⟫_ℝ ≠ 0} := by
  simp_rw [nullChart_pair,Complex.normSq_apply]
  exact isOpen_ne_fun (by fun_prop) continuous_const

theorem nullChart_nonempty {k : Momentum} (hk : k ≠ 0) :
    {z : ℂ | ⟪k,nullChart z⟫_ℝ ≠ 0}.Nonempty := by
  by_contra h
  have e (z : ℂ) : ⟪k,nullChart z⟫_ℝ = 0 := by
    by_contra hn
    exact h ⟨z,hn⟩
  have a := e 0
  have b := e 1
  have c := e (-1)
  have d := e Complex.I
  simp only [nullChart_pair,Complex.normSq_apply] at a b c d
  norm_num at a b c d
  apply hk
  ext i
  rw [PiLp.zero_apply]
  fin_cases i
  · change k 0 = 0
    linarith
  · change k 1 = 0
    linarith
  · change k 2 = 0
    linarith
  · change k 3 = 0
    linarith

end XuGap
