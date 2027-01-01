import ChargeSquare.Normal
import ChargeSquare.Powers
import ChargeSquare.Positivity

/-! The mixed algebra and the frame force a same-chirality square to vanish. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

open LatticeDag.Charges
variable {T : Theory}

theorem all_labels (s : LabelSpaces T) (r : LabelRotations T)
    (m : Matches T) (sp : ChargeSpinT T)
    (d : ∀ n, ∀ V ∈ T.dim n, T.δ 0 V ∈ T.dim (n + 1)) (V : T.L) :
    Killed (T.δ 0 ^ 2) V := by
  obtain ⟨n,h⟩ := s.dim_top V
  exact ⟨n+1, by rw [← pow_mul]; exact long_power r m sp d h (by omega)⟩

/-- No same-chirality relation is assumed. -/
theorem operator_square (hf : Fields T) (s : LabelSpaces T) (r : LabelRotations T)
    (m : Matches T) (sp : ChargeSpinT T) (ca : ChargeActionT T)
    (d : ∀ n, ∀ V ∈ T.dim n, T.δ 0 V ∈ T.dim (n + 1))
    (mix : ∀ V, T.δ 0 (T.δb 0 V) + T.δb 0 (T.δ 0 V) = (T.a : ℂ) • T.dd 0 0 V)
    (der : ∀ μ V, T.δ 0 (T.der μ V) = T.der μ (T.δ 0 V)) :
    T.Q 0 ^ 2 = 0 :=
  zero_on_domain hf (adjoint_square ca) ((normal hf sp ca mix der).pow_right 2)
    (local_killed (by simp [pow_two, (ca.vacuum 0).1]) (square_action sp ca) (all_labels s r m sp d))

theorem label_square (inj : FieldInjective T) (sp : ChargeSpinT T) (ca : ChargeActionT T)
    (zero : T.Q 0 ^ 2 = 0) (V : T.L) : T.δ 0 (T.δ 0 V) = 0 := by
  refine inj _ fun h _ => ?_
  have e := square_action sp ca V h
  rw [zero, zero_mul, mul_zero, zero_add] at e
  simpa only [pow_two, Module.End.mul_apply] using e.symm

end ChargeSquare

#print axioms ChargeSquare.all_labels
#print axioms ChargeSquare.operator_square
#print axioms ChargeSquare.label_square
