import ChargeLimit.CharacterReal
import ChargeLimit.StepAlgebra
import ChargeLimit.WordReturn

/-! The vector difference test has an equivalent version involving
only diagonal readings. This form can be integrated from scalar
first derivatives. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {s t : ℝ}
variable {J : ℝ → Three → EndOp E}

def Diagonal (J : ℝ → Three → EndOp E) : Prop :=
  ∀ t, 0 < t → ∀ a, ‖a‖ ≤ t → ∀ v,
    ‖⟪v,J t a v⟫_ℂ - ⟪v,J t 0 v⟫_ℂ‖ ≤ (⟪v,v⟫_ℂ).re - (⟪v,J t 0 v⟫_ℂ).re

namespace Equations
variable (h : Equations J)

lemma real_loss (φ : h.Character) (ht : 0 < t) :
    ‖φ (1 - h.step t 0)‖ = (φ (1 - h.step t 0)).re := by
  have hu := congrArg Complex.im (show star (φ (h.step t 0)) = φ (h.step t 0) by
    rw [← map_star,h.step_star ht,neg_zero])
  rw [star_def,conj_im] at hu
  have hb := (re_le_norm _).trans
    ((NonUnitalStarAlgHom.norm_apply_le φ _).trans (h.step_bound ht 0))
  have he : φ (1 - h.step t 0) = ((1 - (φ (h.step t 0)).re : ℝ) : ℂ) := by
    rw [map_sub,map_one]
    apply Complex.ext <;> simp
    linarith
  rw [he,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hb),ofReal_re]

include h in
theorem diagonal_iff : Difference J ↔ Diagonal J := by
  have hi : Isometry h.algebra.subtype := fun _ _ => rfl
  refine forall_congr' fun t => forall_congr' fun ht =>
    forall_congr' fun a => forall_congr' fun _ => ?_
  have he := Comparisons.test_iff hi (h.step t a - h.step t 0) (1 - h.step t 0)
  have hf := Comparisons.quadratic_iff hi (h.step t a - h.step t 0) (1 - h.step t 0)
  simp_rw [h.real_loss _ ht] at he
  have hh := he.trans hf.symm
  change (∀ v, ‖(h.step t a).val v - (h.step t 0).val v‖ ≤ ‖v - (h.step t 0).val v‖) ↔
    (∀ v, ‖⟪v,(h.step t a).val v - (h.step t 0).val v⟫_ℂ‖ ≤
      (⟪v,v - (h.step t 0).val v⟫_ℂ).re) at hh
  simpa only [h.val ht,inner_sub_right,Complex.sub_re] using hh

end Equations

variable {D : Type} [AddCommGroup D] [Module ℂ D]
    {G : Entries D} {S : ℝ → Three → D → D}

def DiagonalTest (G : Entries D) (S : ℝ → Three → D → D) : Prop :=
  ∀ t, 0 < t → ∀ a, ‖a‖ ≤ t → ∀ x, ‖G x (S t a x) - G x (S t 0 x)‖ ≤
    (G x x).re - (G x (S t 0 x)).re

theorem ShiftLaw.diagonal_iff (w : ShiftLaw G S) (C : Carrier G) :
    StepTest G S ↔ DiagonalTest G S := by
  rw [← w.test_iff C,(w.equations C).diagonal_iff]
  constructor
  · intro h t ht a ha x
    have he := h t ht a ha (C.eval x)
    rwa [w.action C ht,w.action C ht,C.form,C.form,C.form] at he
  intro h t ht a ha v
  refine C.words.total.induction_on
    (p:=fun u => ‖⟪u,w.step C t a u⟫_ℂ - ⟪u,w.step C t 0 u⟫_ℂ‖ ≤
      (⟪u,u⟫_ℂ).re - (⟪u,w.step C t 0 u⟫_ℂ).re)
    v (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [w.action C ht,w.action C ht,C.form,C.form,C.form]
  exact h t ht a ha x

end ChargeLimit.Heat
