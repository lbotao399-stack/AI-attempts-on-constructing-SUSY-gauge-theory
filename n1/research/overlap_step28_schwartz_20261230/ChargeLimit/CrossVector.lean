import ChargeLimit.CrossJet

/-! Appending a linear insertion costs its Euclidean norm, with a factor
of the comparison price. Right derivatives remove that price at each hit. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Cross
open Minor (Cover)
variable {N : ℕ+} {X Y : Grassmann N} {b c d f ρ : ℝ}

lemma remove (v : Minor.Vector N) (p : Component N) (X : Grassmann N) :
    Paper.deriv p (X * Minor.field N v) =
      v p • X - Paper.deriv p X * Minor.field N v :=
  CliffordAlgebra.contractRight_mul_ι (Q:=(0:QuadraticForm ℂ (Component N → ℂ)))
    (LinearMap.proj p) v.ofLp X

lemma Jet.vector {t : ℝ} (h : Jet ρ d X b) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hρ : 0 ≤ ρ) (ht : t*ρ = 1) (v : Minor.Vector N) :
    Jet ρ (d+t) (X * Minor.field N v) (b * (ρ * ‖v‖)) := by
  have hv := Cover.priced (ρ:=ρ) (N:=N) v
  refine ⟨h.plain.mul hv,fun p => ?_,fun p q => ?_⟩
  · rw [remove]
    refine ((h.plain.smul (v p)).sub ((h.first p).mul hv)).mono ?_
    refine (add_le_add (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v p) hb) le_rfl).trans ?_
    exact le_of_eq (by linear_combination -b * ‖v‖ * ht)
  rw [remove,map_sub,map_smul,remove]
  refine (((h.first q).smul (v p)).sub
    (((h.first p).smul (v q)).sub ((h.second p q).mul hv))).mono ?_
  have hdb := mul_nonneg hd hb
  refine (add_le_add (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v p) hdb)
    (add_le_add (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v q) hdb) le_rfl)).trans ?_
  have hx : 0 ≤ t^2 * b * ρ * ‖v‖ := by positivity
  linear_combination hx - 2*d*b*‖v‖ * ht

end ChargeLimit.Cross
