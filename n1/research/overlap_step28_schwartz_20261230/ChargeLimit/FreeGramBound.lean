import ChargeLimit.FreeGramDiag
import ChargeLimit.MinorEnergy

/-! A uniform bound on the full quadratic form from the entrywise error. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

abbrev Table := Matrix Cube.Input Cube.Input ℂ
abbrev Row := Cube.Input → ℂ

def form (A : Table) (v : Row) : ℂ := star v ⬝ᵥ A *ᵥ v

lemma form_eq (A : Table) (v : Row) :
    form A v = ∑ a, ∑ b, star (v a) * A a b * v b := by
  simp only [form,dotProduct,Matrix.mulVec,Pi.star_apply,Finset.mul_sum,mul_assoc]

def model : Table := Matrix.of diag

lemma model_value (v : Row) : form model v = 2 * (Minor.energy v : ℂ) := by
  rw [form_eq,Minor.energy,Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [model,Matrix.of_apply,diag,if_pos rfl,mul_comm (star _),mul_assoc,
      Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  · intro b _ hb
    rw [model,Matrix.of_apply,diag,if_neg hb.symm,mul_zero,zero_mul]
  simp

theorem error_bound {A : Table} (h : ∀ a b, ‖A a b - diag a b‖ ≤ 1/24) (v : Row) :
    ‖form A v - form model v‖ ≤ Minor.energy v := by
  rw [form_eq,form_eq,← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib,← sub_mul,← mul_sub]
  have hs : (∑ a, ∑ b, (‖v a‖^2 + ‖v b‖^2) / 48) = Minor.energy v := by
    simp only [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      size_input,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum]
    unfold Minor.energy
    ring
  rw [← hs]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
  rw [norm_mul,norm_mul,norm_star]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h a b) (norm_nonneg _)) (norm_nonneg _)).trans ?_
  nlinarith [sq_nonneg (‖v a‖ - ‖v b‖)]

end ChargeLimit.FreeGram
