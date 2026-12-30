import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The scalar functions

The inverse square root with zero convention has closed graph
across rank changes. The low multiplier is continuous, including
both edges of the ramp.
-/

noncomputable section
open Set
namespace XuGap.SharpLow

theorem reciprocal_graph (t r : ℝ) :
    (Real.sqrt t)⁻¹ = r ↔ (t ≤ 0 ∧ r = 0) ∨ (0 ≤ r ∧ t * r^2 = 1) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Real.sqrt_eq_zero_of_nonpos ht,inv_zero]
    constructor
    · exact fun h => Or.inl ⟨ht,h.symm⟩
    · rintro (h|h)
      · exact h.2.symm
      · have hh := mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg r)
        rw [h.2] at hh
        exact False.elim ((not_le.mpr zero_lt_one) hh)
  · have hp := Real.sqrt_pos.mpr ht
    have hsq : t * (Real.sqrt t)⁻¹ ^ 2 = 1 := by
      rw [inv_pow,Real.sq_sqrt ht.le,mul_inv_cancel₀ ht.ne']
    constructor
    · rintro rfl
      exact Or.inr ⟨(inv_pos.mpr hp).le,hsq⟩
    · rintro (h|⟨h,h'⟩)
      · exact False.elim ((not_le.mpr ht) h.1)
      · have he := mul_left_cancel₀ ht.ne' (hsq.trans h'.symm)
        exact (sq_eq_sq₀ (inv_pos.mpr hp).le h).mp he

theorem reciprocal_closed :
    IsClosed {p : ℝ × ℝ | (Real.sqrt p.1)⁻¹ = p.2} := by
  simp only [reciprocal_graph,setOf_and,setOf_or]
  exact ((isClosed_le continuous_fst continuous_const).inter
    (isClosed_eq continuous_snd continuous_const)).union
      ((isClosed_le continuous_const continuous_snd).inter (isClosed_eq (by fun_prop) continuous_const))

def ramp (q t : ℝ) : ℝ := max 0 (min 1 ((q - t) / (3 * q / 4)))

theorem ramp_closed (q : ℝ) :
    IsClosed {p : ℝ × ℝ | ramp q p.1 = p.2} := by
  unfold ramp
  exact isClosed_eq (by fun_prop) continuous_snd

theorem ramp_sq (q t : ℝ) : (ramp q t)^2 ≤ 1 := by
  have h : 0 ≤ ramp q t := le_max_left _ _
  have h' : ramp q t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  nlinarith

theorem ramp_one {q t : ℝ} (hq : 0 < q) (ht : t ≤ q / 4) : ramp q t = 1 := by
  have h : 1 ≤ (q - t) / (3 * q / 4) :=
    (le_div_iff₀ (by linarith : (0:ℝ) < 3 * q / 4)).mpr (by linarith)
  rw [ramp,min_eq_left h,max_eq_right zero_le_one]

theorem ramp_zero {q t : ℝ} (hq : 0 < q) (ht : q ≤ t) : ramp q t = 0 := by
  exact max_eq_left (le_trans (min_le_right _ _)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by linarith)))

#print axioms XuGap.SharpLow.reciprocal_graph
#print axioms XuGap.SharpLow.reciprocal_closed
#print axioms XuGap.SharpLow.ramp
#print axioms XuGap.SharpLow.ramp_closed
#print axioms XuGap.SharpLow.ramp_sq
#print axioms XuGap.SharpLow.ramp_one
#print axioms XuGap.SharpLow.ramp_zero

end XuGap.SharpLow
