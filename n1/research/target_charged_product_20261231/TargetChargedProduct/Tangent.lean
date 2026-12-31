import TargetChargedProduct.Tail
import TargetChargedProduct.Steps

/-! Passing from the mass eigenvalue and the full matrix tail to the coupling-normalized tail. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

def scalarProduct (m : ℕ → ℝ) (u : Interval) : ℝ :=
  ∏ n ∈ Finset.Ico u.first u.last, m n

def drift (β m : ℕ → ℝ) (u : Interval) : ℝ :=
  (∑ n ∈ Finset.Ico u.first u.last, Real.log (m n)) - Real.log (β u.last / β u.first)

def comparison (A : ℕ → Plane) (m : ℕ → ℝ) (u : Interval) : Plane :=
  ((scalarProduct m u : ℂ)⁻¹) • steps A u.first u.last

def corrected (A : ℕ → Plane) (β : ℕ → ℝ) (u : Interval) : Plane :=
  ((β u.first / β u.last : ℝ) : ℂ) • steps A u.first u.last

variable {β m : ℕ → ℝ} {A : ℕ → Plane}

theorem scalar_pos (hm : ∀ i, 0 < m i) (u : Interval) : 0 < scalarProduct m u :=
  Finset.prod_pos fun i _ => hm i

theorem exact_drift (hb : ∀ i, 0 < β i) (hm : ∀ i, 0 < m i) (u : Interval) :
    Real.exp (drift β m u) = scalarProduct m u / (β u.last / β u.first) := by
  rw [drift,Real.exp_sub,← Real.log_prod (fun i _ => (hm i).ne'),
    Real.exp_log (div_pos (hb _) (hb _))]
  exact congrArg (fun x => x / (β u.last / β u.first)) (Real.exp_log (scalar_pos hm u))

theorem renormalize (hb : ∀ i, 0 < β i) (hm : ∀ i, 0 < m i)
    (cost : Tendsto (drift β m) late (𝓝 0))
    (mix : Tendsto (comparison A m) late (𝓝 1)) :
    Tendsto (corrected A β) late (𝓝 1) := by
  have hs : Tendsto (fun u => (Real.exp (drift β m u) : ℂ)) late (𝓝 1) := by
    simpa only [Function.comp_def,Real.exp_zero,Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp cost)
  have hw := hs.smul mix
  rw [one_smul] at hw
  refine hw.congr fun u => ?_
  rw [exact_drift hb hm,comparison,smul_smul,corrected]
  have h := (scalar_pos hm u).ne'
  congr 1
  push_cast
  have h1 := Complex.ofReal_ne_zero.mpr h
  rw [div_eq_mul_inv,inv_div,mul_right_comm,mul_inv_cancel₀ h1,one_mul]

end
end TargetReconstruction.ShortTest.Charged
