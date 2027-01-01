import SectorGap.DefectGrowth
import SectorGap.DefectBound

/-!
# One positive denominator on a cyclic polynomial domain

No spectral theorem or self-adjoint extension for D is assumed. The
defect proof allows factorial size in each of the two letters of D.
-/

noncomputable section
open Finset Filter
open scoped InnerProductSpace
namespace SectorGap.Defect

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D : Module.End ℂ E} {x : E} {f : E →L[ℂ] ℂ}

def residual (D : Module.End ℂ E) (x : E) (f : E →L[ℂ] ℂ) (n : ℕ) : ℝ :=
  ‖⟪inc D x f n,(D^n) x⟫_ℂ‖

def price (D : Module.End ℂ E) (x : E) (f : E →L[ℂ] ℂ) (n : ℕ) : ℝ :=
  (mass D x f n)⁻¹ + ‖inc D x f n‖^2

def Growth (D : Module.End ℂ E) (x : E) : Prop :=
  ∃ C > 0, ∀ᶠ n : ℕ in atTop, ‖(D^n) x‖ ≤ (C*n)^(2*n)

namespace Failure
variable (q : Failure D x f)
include q

theorem start : 0 < residual D x f 0 := by
  have b := mem D x f 0
  rw [space,Submodule.mem_bot] at b
  unfold residual
  rw [inc,b,sub_zero,pow_zero,Module.End.one_apply,value D x f (first_mem D x 0)]
  exact norm_pos_iff.mpr q.bad

theorem factor (n : ℕ) : ∃ t : ℂ,
    (↑‖inc D x f n‖:ℂ)^2 = t * ⟪inc D x f n,(D^n) x⟫_ℂ ∧
    ⟪u D x f (n+1),D (u D x f (n+1))⟫_ℂ =
      -(t * ⟪inc D x f (n+1),(D^(n+1)) x⟫_ℂ) := by
  obtain ⟨y,hy,t,e⟩ := separate D x (mem D x f (n+1))
  refine ⟨t,?_,?_⟩
  · rw [← increment D x f]
    conv_lhs => arg 2; rw [← e]
    rw [inner_add_right,inc_ortho D x f hy,zero_add,inner_smul_right]
  · have a : ⟪u D x f (n+1),D y⟫_ℂ = 0 := by
      rw [value D x f (shift D x hy),killed D x f q.zero hy]
    have b : ⟪u D x f (n+1+1),D ((D^n) x)⟫_ℂ = 0 := by
      rw [value D x f (shift D x (top_mem D x n)),killed D x f q.zero (top_mem D x n)]
    conv_lhs => arg 2; rw [← e,map_add,map_smul]
    rw [inner_add_right,a,zero_add,inner_smul_right,inc,inner_sub_left,pow_succ',
      Module.End.mul_apply,b,zero_sub,mul_neg,neg_neg]

theorem recurrence (n : ℕ) :
    mass D x f n * residual D x f n ≤
      ‖inc D x f n‖^2 * residual D x f (n+1) := by
  obtain ⟨t,a,b⟩ := q.factor n
  have r := congrArg norm a
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),norm_mul] at r
  refine (mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (norm_nonneg _)).trans_eq ?_
  unfold residual
  rw [b,norm_neg,norm_mul,r]
  ring

theorem step (n : ℕ) :
    residual D x f n ≤ price D x f n ^ 2 * residual D x f (n+1) := by
  have pos := q.mass_pos n
  have e : (mass D x f n)⁻¹ * ‖inc D x f n‖^2 ≤ price D x f n ^ 2 := by
    unfold price
    nlinarith [sq_nonneg ((mass D x f n)⁻¹),sq_nonneg (‖inc D x f n‖^2),
      mul_nonneg (inv_pos.mpr pos).le (sq_nonneg ‖inc D x f n‖)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e (norm_nonneg _))
  rw [mul_assoc,le_inv_mul_iff₀ pos]
  exact q.recurrence n

theorem positive (n : ℕ) : 0 < residual D x f n := by
  induction n with
  | zero => exact q.start
  | succ n ih =>
    exact pos_of_mul_pos_right (ih.trans_le (q.step n)) (sq_nonneg _)

theorem impossible_growth (g : Growth D x) : False := by
  obtain ⟨C,hc,b⟩ := g
  have bound_sum (n : ℕ) : ∑ j ∈ range n, price D x f j ≤
      ‖x‖^2 / ‖f x‖^2 + ‖f‖^2 := by
    unfold price
    rw [sum_add_distrib]
    exact add_le_add (q.second n) (budget D x f n)
  refine impossible (fun n => add_nonneg (inv_pos.mpr (q.mass_pos n)).le (sq_nonneg _))
    q.positive q.step bound_sum hc (show 0 ≤ 2 * ‖f‖ by positivity) ?_
  filter_upwards [b] with n hn
  have inorm : ‖inc D x f n‖ ≤ 2 * ‖f‖ := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (bound D x f _) (bound D x f _))
  exact (norm_inner_le_norm _ _).trans (mul_le_mul inorm hn (norm_nonneg _) (by positivity))

end Failure

theorem cyclic (symm : ∀ y z, ⟪D y,z⟫_ℂ = ⟪y,D z⟫_ℂ)
    (pos : ∀ y, ‖y‖^2 ≤ (⟪y,D y⟫_ℂ).re) (g : Growth D x)
    (zero : ∀ n : ℕ, f ((D^(n+1)) x) = 0) : f x = 0 := by
  by_contra bad
  exact Failure.impossible_growth ⟨symm,pos,zero,bad⟩ g

end SectorGap.Defect
#print axioms SectorGap.Defect.Failure.factor
#print axioms SectorGap.Defect.Failure.recurrence
#print axioms SectorGap.Defect.cyclic
