import ChargeLimit.ScalarReal
import ChargeLimit.ScalarDivisor
import ChargeLimit.MassSpectrum
import ChargeLimit.MassPhysical

/-! Move from the affine mass interpolation to the additive
source on the same common spectrum. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

variable {N : ℕ+} {A : FieldOp N} {cut : Lattice N} {V : GaugeField N}

lemma factor_eval (y : ℝ) (hx : 0 ≤ x) :
    (quad y).eval x = (1+x)^2 * MassBound.factor (mass x) y := by
  rw [quad_eval,MassBound.factor,mass]
  have : 1+x ≠ 0 := by positivity
  field_simp
  ring

theorem lift_product (cut : Lattice N) (h : Regular V)
    {f : Component N → ℝ} (hx : 0 < x)
    (he : MassBound.weight (mass x) (matrix cut V) =
      ∏ i, MassBound.factor (mass x) (f i)) :
    lifted cut V x ^ 4 = ∏ i, (quad (f i)).eval x := by
  simp only [factor_eval _ hx.le,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← he]
  have hw : MassBound.weight (mass x) (matrix cut V) =
      ‖gluinoIntegral cut V (mass x) 0‖ ^ 4 :=
    MassBound.physical_weight _ _ h _
  rw [lifted,mul_pow,hw,← pow_mul,← pow_mul,size_eq]
  ring

theorem lifted_product (cut : Lattice N) (h : Regular V) :
    ∃ f : Component N → ℝ, (∀ i, 0 ≤ f i) ∧
      (∀ x : ℝ, 0 < x → lifted cut V x ^ 4 = ∏ i, (quad (f i)).eval x) ∧
      (∀ s ∈ Set.Icc (0:ℝ) 1, ‖gluinoIntegral cut V s 0‖^4 = ∏ i, MassBound.factor s (f i)) := by
  obtain ⟨f,hf,_,hh⟩ := MassBound.spectrum (matrix cut V)
  refine ⟨f,hf,fun x hx => lift_product cut h hx (hh _ (range hx.le)),fun s hs => ?_⟩
  rw [← MassBound.physical_weight cut V h]
  exact hh _ hs

end ChargeLimit.ScalarMass
