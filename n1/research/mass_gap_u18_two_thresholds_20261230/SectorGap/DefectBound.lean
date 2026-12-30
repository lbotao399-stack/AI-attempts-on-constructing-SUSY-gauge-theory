import SectorGap.Krylov
import Mathlib.Tactic.FieldSimp

/-!
# The second Bessel bound

Riesz vectors for a defect are orthogonal for the form of D.
This estimate gains the second power of the word length, which
matters even for factorial bounds on a field and its adjoint.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Finset
namespace SectorGap.Defect

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Module.End ℂ E} {x : E} {f : E →L[ℂ] ℂ}

structure Failure (D : Module.End ℂ E) (x : E) (f : E →L[ℂ] ℂ) : Prop where
  symm : ∀ y z, ⟪D y,z⟫_ℂ = ⟪y,D z⟫_ℂ
  pos : ∀ y, ‖y‖^2 ≤ (⟪y,D y⟫_ℂ).re
  zero : ∀ n : ℕ, f ((D^(n+1)) x) = 0
  bad : f x ≠ 0

def mass (D : Module.End ℂ E) (x : E) (f : E →L[ℂ] ℂ) (n : ℕ) : ℝ :=
  (⟪u D x f (n+1),D (u D x f (n+1))⟫_ℂ).re

namespace Failure
variable (q : Failure D x f)
include q

theorem mass_pos (n : ℕ) : 0 < mass D x f n := by
  have hn : u D x f (n+1) ≠ 0 := by
    intro h
    have r := value D x f (first_mem D x n)
    rw [h,inner_zero_left] at r
    exact q.bad r.symm
  exact (sq_pos_of_pos (norm_pos_iff.mpr hn)).trans_le (q.pos _)

theorem crosses {m n : ℕ} (lt : n < m) :
    ⟪u D x f (m+1),D (u D x f (n+1))⟫_ℂ = 0 := by
  have h := increasing D x (Nat.succ_le_succ lt) (shift D x (mem D x f (n+1)))
  rw [value D x f h,killed D x f q.zero (mem D x f (n+1))]

theorem disjoint {m n : ℕ} (ne : m ≠ n) :
    ⟪u D x f (m+1),D (u D x f (n+1))⟫_ℂ = 0 := by
  rcases lt_or_gt_of_ne ne with l|l
  · rw [← q.symm,← inner_conj_symm,q.crosses l,map_zero]
  exact q.crosses l

omit q in
def bundle (D : Module.End ℂ E) (x : E) (f : E →L[ℂ] ℂ) (n : ℕ) : E :=
  ∑ j ∈ range n, (((mass D x f j)⁻¹:ℝ) : ℂ) • u D x f (j+1)

omit q in
theorem bundle_value (n : ℕ) :
    ⟪bundle D x f n,x⟫_ℂ = ((∑ j ∈ range n, (mass D x f j)⁻¹ : ℝ) : ℂ) * f x := by
  rw [bundle,sum_inner,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_smul_left,Complex.conj_ofReal,value D x f (first_mem D x j)]

theorem bundle_bound (n : ℕ) :
    ‖bundle D x f n‖^2 ≤ ∑ j ∈ range n, (mass D x f j)⁻¹ := by
  refine (q.pos _).trans_eq ?_
  rw [bundle,sum_inner,Complex.re_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [inner_smul_left,Complex.conj_ofReal,map_sum,inner_sum,sum_eq_single_of_mem j hj]
  · rw [map_smul,inner_smul_right,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    change (mass D x f j)⁻¹ * ((mass D x f j)⁻¹ * mass D x f j) = _
    rw [inv_mul_cancel₀ (q.mass_pos j).ne',mul_one]
  · intro k _ ne
    rw [map_smul,inner_smul_right,q.disjoint (Ne.symm ne),mul_zero]

theorem second (n : ℕ) :
    ∑ j ∈ range n, (mass D x f j)⁻¹ ≤ ‖x‖^2 / ‖f x‖^2 := by
  let T := ∑ j ∈ range n, (mass D x f j)⁻¹
  have ht : 0 ≤ T := sum_nonneg fun j _ => (inv_pos.mpr (q.mass_pos j)).le
  have b : T * ‖f x‖ ≤ ‖bundle D x f n‖ * ‖x‖ := by
    have e := norm_inner_le_norm (𝕜 := ℂ) (bundle D x f n) x
    rw [bundle_value,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht] at e
    exact e
  have s := pow_le_pow_left₀ (mul_nonneg ht (norm_nonneg _)) b 2
  rw [mul_pow,mul_pow] at s
  have u : T^2 * ‖f x‖^2 ≤ T * ‖x‖^2 :=
    s.trans (mul_le_mul_of_nonneg_right (q.bundle_bound n) (sq_nonneg _))
  have hp := sq_pos_of_pos (norm_pos_iff.mpr q.bad)
  rcases ht.eq_or_lt with h|h
  · exact h.ge.trans (div_nonneg (sq_nonneg _) hp.le)
  apply (le_div_iff₀ hp).mpr
  apply (mul_le_mul_iff_of_pos_left h).mp
  rw [← mul_assoc,← sq]
  exact u

end Failure
end SectorGap.Defect
#print axioms SectorGap.Defect.Failure.disjoint
#print axioms SectorGap.Defect.Failure.second
