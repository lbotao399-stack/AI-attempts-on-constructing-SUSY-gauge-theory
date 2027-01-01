import XuGap.NullChart
import XuGap.SpinWeight

/-!
# Homogeneous spinors and real future directions

The second spinor argument is dotted. On the real cone it is
the conjugate of the first. Spatial transfer entries are lower
components, as in nullChart_spin.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

abbrev WeylPair := Fin 2 → ℂ

def spinRay (u : WeylPair) : Momentum :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![
    Complex.normSq (u 0) + Complex.normSq (u 1),
    2*(u 1*conj (u 0)).re, -2*(u 1*conj (u 0)).im,
    Complex.normSq (u 0) - Complex.normSq (u 1)]

def spinSymbol (k : Momentum) (u z : WeylPair) : ℂ :=
  u 0 * (((k 0:ℂ)+k 3)*z 0 + ((k 1:ℂ)-Complex.I*k 2)*z 1) +
  u 1 * (((k 1:ℂ)+Complex.I*k 2)*z 0 + ((k 0:ℂ)-k 3)*z 1)

theorem spinRay_pair (k : Momentum) (u : WeylPair) :
    (↑⟪k,spinRay u⟫_ℝ : ℂ) = spinSymbol k u (conj u) := by
  rw [PiLp.inner_apply,Fin.sum_univ_four]
  simp only [RCLike.inner_apply,conj_trivial]
  change (↑((Complex.normSq (u 0)+Complex.normSq (u 1))*k 0 +
    2*(u 1*conj (u 0)).re*k 1 + -2*(u 1*conj (u 0)).im*k 2 +
    (Complex.normSq (u 0)-Complex.normSq (u 1))*k 3) : ℂ) = _
  apply Complex.ext <;> simp [spinSymbol,Complex.mul_re,Complex.mul_im,
    Complex.normSq_apply] <;> ring

theorem spinRay_line (z : ℂ) : spinRay (spinLine z) = nullChart z := by
  ext i
  fin_cases i <;> simp [spinRay,spinLine,nullChart]

theorem spinRay_other (z : ℂ) (k : Momentum) :
    ⟪k,spinRay (spinOther z)⟫_ℝ =
      (1+Complex.normSq z)*k 0 - 2*z.re*k 1 +
      2*z.im*k 2 - (1-Complex.normSq z)*k 3 := by
  rw [PiLp.inner_apply,Fin.sum_univ_four]
  simp only [RCLike.inner_apply,conj_trivial]
  change (Complex.normSq (-conj z) + Complex.normSq 1)*k 0 +
    2*((1:ℂ)*conj (-conj z)).re*k 1 + -2*((1:ℂ)*conj (-conj z)).im*k 2 +
    (Complex.normSq (-conj z)-Complex.normSq 1)*k 3 = _
  simp
  ring

theorem spinRay_time (u : WeylPair) : spinRay u 0 =
    Complex.normSq (u 0) + Complex.normSq (u 1) := rfl

theorem spinRay_pos {u : WeylPair} (h : u ≠ 0) : 0 < spinRay u 0 := by
  rw [spinRay_time]
  have p := Complex.normSq_nonneg (u 0)
  have q := Complex.normSq_nonneg (u 1)
  by_contra! e
  apply h
  ext i
  fin_cases i
  · exact Complex.normSq_eq_zero.mp (show Complex.normSq (u 0) = 0 by linarith)
  · exact Complex.normSq_eq_zero.mp (show Complex.normSq (u 1) = 0 by linarith)

theorem spinRay_continuous : Continuous spinRay := by
  unfold spinRay
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Complex.normSq_apply] <;> fun_prop

end XuGap
