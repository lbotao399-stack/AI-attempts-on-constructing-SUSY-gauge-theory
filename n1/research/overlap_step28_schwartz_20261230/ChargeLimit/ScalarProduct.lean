import ChargeLimit.ScalarLift
import ChargeLimit.ScalarOriented

/-! No sign change is hidden in the fourth power.
Every coefficient is itself an oriented nonnegative Berezin reading. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

variable {N : ℕ+} {A : FieldOp N} {cut : Lattice N} {V : GaugeField N}

theorem product (cut : Lattice N) (h : Regular V) :
    ∃ f : Component N → ℝ, (∀ i, 0 ≤ f i) ∧
      (source cut V)^4 = ∏ i, quad (f i) := by
  obtain ⟨f,hf,he,_⟩ := lifted_product cut h
  refine ⟨f,hf,Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (0:ℝ)).mono ?_)⟩
  intro x hx
  change eval x _ = eval x _
  rw [eval_pow,source_eval cut h (show 0 < x from hx),eval_prod]
  exact he x hx

theorem balanced (cut : Lattice N) (h : Regular V) : Balanced (source cut V) := by
  obtain ⟨f,hf,he⟩ := product cut h
  apply divisor hf _ he
  rw [source_eval cut h zero_lt_one]
  exact lifted_pos cut h zero_lt_one

open scoped ComplexOrder in
theorem nonnegative (cut : Lattice N) (h : Regular V) (j : ℕ) :
    0 ≤ Minor.value (matrix cut V) (moment N j) := by
  rw [← source_coeff cut h]
  exact Complex.le_def.mpr ⟨(balanced cut h).pos j,rfl⟩

theorem dominates (cut : Lattice N) (h : Regular V) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    ‖gluinoIntegral cut V x 0‖ ≤ (source cut V).eval x := by
  obtain ⟨f,hf,he,hs⟩ := lifted_product cut h
  rw [source_eval cut h hx.1]
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (lifted_pos cut h hx.1).le
  rw [he x hx.1,hs x ⟨hx.1.le,hx.2⟩]
  refine Finset.prod_le_prod (fun i _ => MassBound.factor_nonneg ⟨hx.1.le,hx.2⟩ (hf i))
    (fun i _ => ?_)
  rw [quad_eval,MassBound.factor]
  have := hx.1
  have := hf i
  linarith only [show 0 ≤ x^2 * f i by positivity, show 0 ≤ x * f i by positivity]

end ChargeLimit.ScalarMass
