import ChargeLimit.FreeGramBound

/-! Coercivity, strict positivity and invertibility with numerical stability in every complex entry. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

open scoped ComplexOrder

variable {A : Table} {v : Row}

lemma energy_pos (hv : v ≠ 0) : 0 < Minor.energy v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun a _ => sq_nonneg ‖v a‖)
    ⟨i,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr hi) 2⟩

theorem lower (h : ∀ a b, ‖A a b - diag a b‖ ≤ 1/24) (v : Row) :
    Minor.energy v ≤ (form A v).re := by
  have hh := (Complex.re_le_norm (form model v - form A v)).trans
    ((norm_sub_rev _ _).trans_le (error_bound h v))
  rw [Complex.sub_re,model_value,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] at hh
  norm_num at hh
  linarith

theorem positive (ha : A.IsHermitian) (h : ∀ a b, ‖A a b - diag a b‖ ≤ 1/24) :
    A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ha fun v hv => ?_
  exact Complex.lt_def.mpr ⟨(energy_pos hv).trans_le (lower h _),
    (show (form A v).im = 0 from ha.im_star_dotProduct_mulVec_self v).symm⟩

theorem nonsingular (h : ∀ a b, ‖A a b - diag a b‖ ≤ 1/24) : IsUnit A := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  by_contra hn
  have hp := (energy_pos (sub_ne_zero.mpr hn)).trans_le (lower h (u-v))
  simp [form,Matrix.mulVec_sub,huv] at hp

end ChargeLimit.FreeGram
