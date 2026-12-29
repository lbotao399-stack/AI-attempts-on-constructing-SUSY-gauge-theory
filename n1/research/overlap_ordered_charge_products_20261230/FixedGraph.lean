import SmoothOperators

/-!
# Fixed compact tests are moderate on the original domain
-/
noncomputable section
open Filter GoT
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {B : I → ℝ}

theorem fixed_bound (h : Rules T) (V : T.L) (g : Test) :
    (graph T).Moderate f B (fun _ => T.field V g) := by
  obtain ⟨N, bound⟩ := h.field_bound V
  intro k
  obtain ⟨C,s,hb⟩ := bound k
  let cost := C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) g
  refine ⟨k+N, 0, |cost|, abs_nonneg _, Eventually.of_forall fun i v => ?_⟩
  rw [pow_zero, mul_one]
  exact (hb g v).trans (mul_le_mul_of_nonneg_right (le_abs_self cost) ((graph T).nonneg _ _))

#print axioms LocalCharge.fixed_bound
end LocalCharge
