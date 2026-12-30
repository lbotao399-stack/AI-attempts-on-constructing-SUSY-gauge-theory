import Paper.ChiralBound
import Paper.SourceContinuity
import Paper.MarkedTest

/-! # Strict positivity in the physical Wilson integral

The test need be continuous at only one positive lift. The numerator
has the orientation of the reference integral. The denominator is the
full massless partition function, including all sectors. -/

namespace Paper.PairFlip
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ}

private theorem integral_pos {E : Type} [MeasurableSpace E] [TopologicalSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {f : E → ℂ} (hf : Integrable f μ)
    (p : ∀ x, 0 ≤ f x) {x : E} (h : ContinuousAt f x) (a : f x ≠ 0) :
    0 < ∫ y, f y ∂μ := by
  have b : ∀ y, 0 ≤ (f y).re := fun y => (Complex.le_def.mp (p y)).1
  have d : (f x).re ≠ 0 := fun z => a (Complex.ext z (Complex.le_def.mp (p x)).2.symm)
  have t : 0 < ∫ y, (f y).re ∂μ := by
    rw [integral_pos_iff_support_of_nonneg b hf.re]
    exact Measure.measure_pos_of_mem_nhds μ (x:=x)
      ((Complex.continuous_re.continuousAt.comp h).eventually_ne d)
  have m : 0 ≤ ∫ y, f y ∂μ := integral_nonneg p
  refine m.lt_of_ne fun z => ?_
  have r : (∫ y, (f y).re ∂μ) = (∫ y, f y ∂μ).re := integral_re hf
  rw [r,← z,Complex.zero_re] at t
  exact lt_irrefl _ t

/-- A strict witness in the support suffices. The fixed exterior
polynomial X is allowed to have a scalar contact subtraction. -/
theorem expectation_pos (β : ℝ) (hc : IsCutoff c)
    (X : Grassmann N) (p : ∀ V, Regular V →
      0 ≤ berezin (gaussian (onSpin chargeConj * overlap (opposite N) V) * X) / massIntegral N)
    (H : GaugeField (N*2) → ℝ) (q : ∀ U, 0 ≤ H U)
    (t : Tame fun U => (H U : ℂ) • X)
    {W : GaugeField (N*2)} (u : 0 < wilsonWeight β c W)
    (r : ContinuousAt H W) (d : 0 < H W)
    (z : berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks W)) * X) ≠ 0) :
    0 < expectation β c (fun U => (H U : ℂ) • X) := by
  let w := wilsonFamily N β hc
  let F := fun U => (H U : ℂ) • X
  let A := fun V => berezin (gaussian (onSpin chargeConj * overlap (opposite N) V) * X)
  let f := fun U => integrand (opposite N) w F U / massIntegral N
  have e (U) : f U = ((w.density U : ℂ) * (H U : ℂ)) *
      (A (fermionLinks U)/massIntegral N) := by
    simp only [f,F,integrand,mul_smul_comm,map_smul,smul_eq_mul,
      mul_div_assoc,mul_assoc]
    rfl
  have nn (U) : 0 ≤ f U := by
    rw [e]
    by_cases b : w.density U=0
    · simp [b]
    exact mul_nonneg (mul_nonneg (by exact_mod_cast w.nonneg U) (by exact_mod_cast q U))
      (p _ (w.regular U b))
  have u' : 0 < w.density W := u
  have a := (Retained.positive_iff w (fermionLinks W)).mpr ⟨W,rfl,u'⟩
  have b : ContinuousAt A (fermionLinks W) := Berezin.on_fibre (opposite N) w X a
  have cf : ContinuousAt f W := by
    rw [funext e]
    exact (((Complex.continuous_ofReal.comp w.continuous).continuousAt).fun_mul
      (Complex.continuous_ofReal.continuousAt.comp r)).fun_mul
      ((b.comp links_continuous.continuousAt).div_const _)
  have fn : f W ≠ 0 := by
    rw [e]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr u'.ne')
      (Complex.ofReal_ne_zero.mpr d.ne')) (div_ne_zero z mass_ne)
  have b := integral_pos ((integrand_integrable (opposite N) w t).div_const (massIntegral N))
    nn cf fn
  rw [expectation,partition_function β hc,div_mul_eq_div_div_swap]
  refine div_pos ?_ (finite_functional _ (wilsonFamily N β hc)).2.2.2.1
  rw [integral_div] at b
  exact b

variable {k : ℕ} (x : Fin k → Lattice N × Bool) (hx : Function.Injective x)
include hx

/-- Choose one nonzero retained test. A fine mark can then be included
if it is positive and continuous at a positive lift. -/
theorem witnessed (β : ℝ) (hc : IsCutoff c) {W : GaugeField (N*2)}
    (u : 0 < wilsonWeight β c W)
    (z : reading (opposite N) (fermionLinks W) x W ≠ 0) :
    0 < expectation β c (fun U =>
      (List.ofFn fun j => latticeField (x j).1 U (.bilinear (x j).2)).prod) := by
  let X := (List.ofFn fun j => latticeField (x j).1 W (.bilinear (x j).2)).prod
  have nz : berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks W)) * X) ≠ 0 :=
    (div_ne_zero_iff.mp z).1
  have a := expectation_pos β hc X (fun V r => weight _ _ r x hx W) (fun _ => 1)
    (fun _ => zero_le_one) (tame_const _) u continuousAt_const one_pos nz
  simp only [Complex.ofReal_one,one_smul] at a
  exact a

end
end Paper.PairFlip
