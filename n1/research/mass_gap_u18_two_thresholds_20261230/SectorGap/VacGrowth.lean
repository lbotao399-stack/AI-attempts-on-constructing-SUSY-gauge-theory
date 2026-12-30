import SectorGap.Alternating
import SectorGap.DyadMoment

/-!
# Carrying the growth condition through a commuting letter

The letter need only have an adjoint on the invariant domain. At
order n the estimate uses the original vector at order 2n and half the next weight. It
avoids any bound on mixed moments and uses no bounded commutant.
-/

noncomputable section
namespace SectorGap.Defect
open Filter
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D W Z : Module.End ℂ E} {x : E}

structure Denominator (D : Module.End ℂ E) : Prop where
  symm : ∀ y z, ⟪D y,z⟫_ℂ = ⟪y,D z⟫_ℂ
  pos : ∀ y, ‖y‖^2 ≤ (⟪y,D y⟫_ℂ).re

theorem doubled (a : Denominator D) (c : Commute D W)
    (adj : ∀ y v, ⟪y,W v⟫_ℂ = ⟪Z y,v⟫_ℂ) (x : E) (n : ℕ) :
    ‖(D^n) (W x)‖^2 ≤ ‖Z (W x)‖ * ‖(D^(2*n)) x‖ := by
  rw [← self_re,move_powers a.symm,← Module.End.mul_apply,← pow_add,← two_mul,
    ← Module.End.mul_apply,(c.pow_left _).eq,Module.End.mul_apply,adj]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

theorem halve {n : ℕ} {t u C : ℝ} (hc : 0 ≤ C)
    (h : t^2 * u^(2*(2*n)) ≤ C^2 * (2 * (n:ℝ))^(2*(2*n))) :
    t * (u/2)^(2*n) ≤ C * (n:ℝ)^(2*n) := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (by positivity))
  have p (s : ℝ) : (s^(2*n))^2 = s^(2*(2*n)) := by rw [← pow_mul,Nat.mul_comm (2*n) 2]
  rw [mul_pow t,mul_pow C,p,p,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  rw [mul_pow (2:ℝ)] at h
  exact h.trans_eq (by ring)

theorem Sparse.carry (g : Sparse D x) (a : Denominator D) (c : Commute D W)
    (adj : ∀ y v, ⟪y,W v⟫_ℂ = ⟪Z y,v⟫_ℂ) : Sparse D (W x) := by
  obtain ⟨w,hw,div,K,hK,est⟩ := g
  let L := ‖Z (W x)‖ * K + 1
  have lk : ‖Z (W x)‖ * K ≤ L^2 := by
    unfold L
    nlinarith [mul_nonneg (norm_nonneg (Z (W x))) hK]
  have lp : 0 ≤ L := by unfold L; positivity
  refine ⟨fun m => w (m+1) / 2,fun m => div_nonneg (hw _) (by norm_num),?_,L,lp,?_⟩
  · intro h
    apply div
    apply (summable_nat_add_iff 1).mp
    simpa using h.mul_right 2
  · have shift : Tendsto (fun n : ℕ => n+1) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
    filter_upwards [shift.eventually est] with m e
    have eq : size (m+1) = 2 * size m := by rw [size_next,two_mul]
    let n := size m
    rw [eq,Nat.cast_mul,Nat.cast_ofNat] at e
    apply halve lp
    have h := mul_le_mul_of_nonneg_right (doubled a c adj x n)
      (pow_nonneg (hw (m+1)) (2*(2*n)))
    rw [mul_assoc ‖Z (W x)‖] at h
    have br := h.trans (mul_le_mul_of_nonneg_left e (norm_nonneg _))
    rw [← mul_assoc ‖Z (W x)‖] at br
    exact br.trans (mul_le_mul_of_nonneg_right lk (by positivity))

theorem pair_zero {A B : Module.End ℂ E} (a : Denominator A) (b : Denominator B)
    (ab : Commute A B) (f : E →L[ℂ] ℂ) (zero : ∀ z, f ((A*B) z) = 0)
    (ga : Sparse A x) (gb : Sparse B x) : f x = 0 := by
  apply cyclic_sparse b.symm b.pos gb
  intro n
  have g : Sparse A ((B^(n+1)) x) :=
    ga.carry a (ab.pow_right _) (fun y v => (move_powers b.symm _ y v).symm)
  apply cyclic_sparse a.symm a.pos g
  intro m
  rw [← Module.End.mul_apply,pow_succ' A,pow_succ' B,← mul_assoc,
    mul_assoc A,(ab.pow_left m).eq,← mul_assoc,mul_assoc (A*B),Module.End.mul_apply]
  exact zero _

#print axioms SectorGap.Defect.doubled
#print axioms SectorGap.Defect.halve
#print axioms SectorGap.Defect.Sparse.carry
#print axioms SectorGap.Defect.pair_zero
end SectorGap.Defect
