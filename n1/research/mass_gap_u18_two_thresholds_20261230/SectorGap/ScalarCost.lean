import SectorGap.PeelCosts

/-!
# The cost of the zero-list subtraction

The upper bound and the witness use a prescribed scalar on the doubled
disk. On the inner disk we compare that same scalar with the one obtained
from the ordinary zeros. No bound on the raw extensive logarithms enters.
-/

noncomputable section
open Metric Set
open scoped ComplexConjugate
namespace SectorGap.ZeroGrid.Chart

variable {R : ℝ} {A W : ℂ → ℂ} (C : Chart R A)

theorem mean (p : 0 < R) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    2 * (C.price.W z).re = Real.log ‖C.H z‖ + Real.log ‖C.H (conj z)‖ := by
  have n (w : ℂ) (hw : w ∈ ball (0:ℂ) R) := norm_ne_zero_iff.mpr (C.nz w (coord_bound p hw))
  rw [← Real.log_mul (n z hz) (n _ (SymmetricLog.reflects hz)),← C.price.eq z hz,
    pow_two,← Real.exp_add,Real.log_exp,two_mul]

theorem cost (p : 0 < R) (d : DifferentiableOn ℂ A (ball 0 (2*R)))
    (u : DifferentiableOn ℂ W (ball 0 (2*R)))
    (sym : ∀ z ∈ ball (0:ℂ) R, W (conj z) = conj (W z))
    {M D : ℝ} (b : ∀ z ∈ ball (0:ℂ) (2*R), ‖Complex.exp (-W z) * A z‖ ≤ Real.exp M)
    (w : ∃ y : ℝ, |y| ≤ R/4 ∧ Real.exp (-D) ≤ ‖Complex.exp (-W y) * A y‖) :
    (C.n:ℝ) ≤ (M+D)/toll ∧
      ∀ z ∈ ball (0:ℂ) R, -M ≤ (W z).re - (C.price.W z).re ∧
        (W z).re - (C.price.W z).re ≤ tax * (M+D) - M := by
  let U (z : ℂ) := Complex.exp (-(M:ℂ) - W z)
  have du : DifferentiableOn ℂ U (ball 0 (2*R)) := (u.const_sub _).cexp
  have e (z : ℂ) :
      ‖U z * A z‖ = Real.exp (-M) * ‖Complex.exp (-W z) * A z‖ := by
    unfold U
    rw [sub_eq_add_neg,Complex.exp_add,mul_assoc,norm_mul,Complex.norm_exp,Complex.neg_re,
      Complex.ofReal_re]
  have t (z : ℂ) (hz : z ∈ ball (0:ℂ) (2*R)) : ‖U z * A z‖ ≤ 1 := by
    rw [e]
    apply le_trans (mul_le_mul_of_nonneg_left (b _ hz) (Real.exp_pos _).le)
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  obtain ⟨y,hy,wy⟩ := w
  have low : Real.exp (-(M+D)) ≤ ‖U y * A y‖ := by
    rw [e,neg_add,Real.exp_add]
    exact mul_le_mul_of_nonneg_left wy (Real.exp_pos _).le
  obtain ⟨count,price⟩ := C.necessary p d du (fun _ _ => Complex.exp_ne_zero _) t ⟨y,hy,low⟩
  have log (z : ℂ) (hz : z ∈ ball (0:ℂ) R) :
      Real.log ‖U z * C.H z‖ = -M - (W z).re + Real.log ‖C.H z‖ := by
    unfold U
    rw [norm_mul,Complex.norm_exp,Real.log_mul (Real.exp_pos _).ne'
      (norm_ne_zero_iff.mpr (C.nz z (coord_bound p hz))),Real.log_exp,
      Complex.sub_re,Complex.neg_re,Complex.ofReal_re]
  refine ⟨count,fun z hz => ?_⟩
  have hc := SymmetricLog.reflects hz
  have direct := price z hz
  have back' := price _ hc
  rw [log z hz] at direct
  rw [log _ hc,sym z hz,Complex.conj_re] at back'
  have av := C.mean p hz
  constructor <;> linarith [direct.1,direct.2,back'.1,back'.2]

theorem spend {P : ℂ → ℂ} {M E : ℝ} {z : ℂ}
    (h : (W z).re - (C.price.W z).re ≤ E - M)
    (b : ‖Complex.exp (-W z) * P z‖ ≤ Real.exp M) :
    ‖C.adjusted P z‖ ≤ Real.exp E := by
  have eq : C.adjusted P z =
      Complex.exp (W z - C.price.W z) * (Complex.exp (-W z) * P z) := by
    rw [adjusted,← mul_assoc,← Complex.exp_add,show W z - C.price.W z + -W z =
      -C.price.W z by ring]
  rw [eq,norm_mul,Complex.norm_exp,Complex.sub_re]
  apply le_trans (mul_le_mul (Real.exp_le_exp.mpr h) b (norm_nonneg _) (Real.exp_pos _).le)
  rw [← Real.exp_add,sub_add_cancel]

end SectorGap.ZeroGrid.Chart

#print axioms SectorGap.ZeroGrid.Chart.mean
#print axioms SectorGap.ZeroGrid.Chart.cost
#print axioms SectorGap.ZeroGrid.Chart.spend
