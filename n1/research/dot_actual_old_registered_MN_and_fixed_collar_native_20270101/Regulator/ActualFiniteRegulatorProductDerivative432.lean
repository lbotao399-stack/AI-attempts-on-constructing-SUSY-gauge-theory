import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace ActualFiniteRegulatorProduct
variable {X P : Type*} [MeasurableSpace X] [DecidableEq P]

def coeff (P₀ : Finset P) (w δ : P → X → ℂ) (F : X → ℂ) (T : Finset P) (x : X) : ℂ :=
  F x * (∏ p ∈ T, δ p x) * ∏ p ∈ P₀ \ T, w p x

def value (P₀ : Finset P) (w δ : P → X → ℂ) (F : X → ℂ) (z : ℂ) (x : X) : ℂ :=
  F x * ∏ p ∈ P₀, (w p x + z * δ p x)

def marker (P₀ : Finset P) (w δ : P → X → ℂ) (F : X → ℂ) (z : ℂ) (x : X) : ℂ :=
  F x * ∑ p ∈ P₀, δ p x * ∏ q ∈ P₀.erase p, (w q x + z * δ q x)

theorem expansion (P₀ : Finset P) (w δ : P → X → ℂ) (F : X → ℂ) (z : ℂ) (x : X) :
    value P₀ w δ F z x = ∑ T ∈ P₀.powerset, z ^ T.card * coeff P₀ w δ F T x := by
  unfold value coeff
  simp only [add_comm (w _ _), Finset.prod_add, Finset.prod_mul_distrib, Finset.prod_const, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  ring

theorem point_deriv (P₀ : Finset P) (w δ : P → X → ℂ) (F : X → ℂ) (z : ℂ) (x : X) :
    HasDerivAt (fun v => value P₀ w δ F v x) (marker P₀ w δ F z x) z := by
  unfold value marker
  have hd (p : P) (hp : p ∈ P₀) : HasDerivAt (fun v : ℂ => w p x + v * δ p x) (δ p x) z := by
    simpa using (((hasDerivAt_id z).mul_const (δ p x)).const_add (w p x))
  have h := (HasDerivAt.fun_finsetProd hd).const_mul (F x)
  have he : (∑ i ∈ P₀, (∏ j ∈ P₀.erase i, (w j x + z * δ j x)) • δ i x) =
      ∑ i ∈ P₀, δ i x * ∏ j ∈ P₀.erase i, (w j x + z * δ j x) := by
    apply Finset.sum_congr rfl
    intro p hp
    simp [smul_eq_mul, mul_comm]
  rw [he] at h
  exact h

theorem marker_expansion (P₀ : Finset P) (w δ : P → X → ℂ) (F : X → ℂ) (z : ℂ) (x : X) :
    marker P₀ w δ F z x = ∑ T ∈ P₀.powerset, (T.card : ℂ) * z ^ (T.card - 1) * coeff P₀ w δ F T x := by
  have h := point_deriv P₀ w δ F z x
  simp_rw [expansion] at h
  exact h.unique (HasDerivAt.fun_sum (fun T hT => (hasDerivAt_pow T.card z).mul_const (coeff P₀ w δ F T x)))

theorem integral_deriv (μ : Measure X) (P₀ : Finset P) (w δ : P → X → ℂ) (F : X → ℂ)
    (hI : ∀ T ∈ P₀.powerset, Integrable (coeff P₀ w δ F T) μ) (z : ℂ) :
    HasDerivAt (fun v => ∫ x, value P₀ w δ F v x ∂μ) (∫ x, marker P₀ w δ F z x ∂μ) z := by
  have hv : (fun v => ∫ x, value P₀ w δ F v x ∂μ) = fun v =>
      ∑ T ∈ P₀.powerset, v ^ T.card * ∫ x, coeff P₀ w δ F T x ∂μ := by
    funext v
    simp_rw [expansion]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro T hT
      exact (hI T hT).const_mul _
  have hm : (∫ x, marker P₀ w δ F z x ∂μ) =
      ∑ T ∈ P₀.powerset, ((T.card : ℂ) * z ^ (T.card - 1)) * ∫ x, coeff P₀ w δ F T x ∂μ := by
    simp_rw [marker_expansion]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro T hT
      exact (hI T hT).const_mul _
  rw [hv, hm]
  exact HasDerivAt.fun_sum (fun T hT => (hasDerivAt_pow T.card z).mul_const _)

#print axioms expansion
#print axioms point_deriv
#print axioms marker_expansion
#print axioms integral_deriv
end ActualFiniteRegulatorProduct
