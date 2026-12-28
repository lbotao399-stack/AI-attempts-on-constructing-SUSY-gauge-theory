import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
set_option linter.unusedSectionVars false
namespace XuGap.ActualU1BlockShiftU01
noncomputable section
open scoped Matrix BigOperators Matrix.L2OpNorm
open Complex Finset
variable {P F : Type*} [Fintype P] [DecidableEq P] [Fintype F] [DecidableEq F]
abbrev Fiber (F : Type*) := Matrix F F ℂ
abbrev Full (P F : Type*) := Matrix (P×F) (P×F) ℂ

/-- Literal covariant sparse shift with one block per source site. -/
def blockShift (π : Equiv.Perm P) (h : P→Fiber F) : Full P F :=
  fun i j => if j.1=π i.1 then h i.1 i.2 j.2 else 0

theorem blockShift_mul (π τ : Equiv.Perm P) (h k : P→Fiber F) :
    blockShift π h*blockShift τ k =
      blockShift (π.trans τ) (fun x => h x*k (π x)) := by
  ext i j
  rcases i with ⟨x,a⟩
  rcases j with ⟨y,b⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,blockShift,Equiv.trans_apply]
  rw [Finset.sum_eq_single (π x)]
  · by_cases hy : y=τ (π x)
    · simp [hy,Matrix.mul_apply]
    · simp [hy]
  · intro z hz hne
    simp [hne]
  · simp

theorem blockShift_star (π : Equiv.Perm P) (h : P→Fiber F) :
    star (blockShift π h)=blockShift π.symm (fun x => star (h (π.symm x))) := by
  ext i j
  change star (blockShift π h j i)=blockShift π.symm (fun x=>star (h (π.symm x))) i j
  by_cases hxy : i.1=π j.1
  · have hh : j.1=π.symm i.1 := by rw [hxy,Equiv.symm_apply_apply]
    simp only [blockShift,if_pos hxy,if_pos hh]
    change star (h j.1 j.2 i.2)=star (h (π.symm i.1) j.2 i.2)
    rw [←hh]
  · have hh : j.1≠π.symm i.1 := by
      intro he
      apply hxy
      rw [he,Equiv.apply_symm_apply]
    simp only [blockShift,if_neg hxy,if_neg hh,star_zero]

theorem blockShift_one : blockShift (Equiv.refl P) (fun _ => (1:Fiber F))=(1:Full P F) := by
  ext i j
  rcases i with ⟨x,a⟩
  rcases j with ⟨y,b⟩
  by_cases hx : x=y <;> by_cases ha : a=b <;> simp [blockShift,Matrix.one_apply,Prod.mk.injEq,hx,ha,eq_comm]

theorem blockShift_sub (π : Equiv.Perm P) (h k : P→Fiber F) :
    blockShift π h-blockShift π k=blockShift π (fun x=>h x-k x) := by
  ext i j
  by_cases he : j.1=π i.1 <;> simp [blockShift,he]

theorem blockShift_unitaryL (π : Equiv.Perm P) (h : P→Fiber F)
    (hh : ∀ x, star (h x)*h x=1) : star (blockShift π h)*blockShift π h=1 := by
  rw [blockShift_star,blockShift_mul]
  have he : π.symm.trans π=Equiv.refl P := Equiv.symm_trans_self π
  rw [he]
  simp_rw [hh]
  exact blockShift_one

theorem blockShift_unitaryR (π : Equiv.Perm P) (h : P→Fiber F)
    (hh : ∀ x, h x*star (h x)=1) : blockShift π h*star (blockShift π h)=1 := by
  rw [blockShift_star,blockShift_mul]
  have he : π.trans π.symm=Equiv.refl P := Equiv.self_trans_symm π
  rw [he]
  simp_rw [Equiv.symm_apply_apply,hh]
  exact blockShift_one

theorem blockShift_mulVec (π : Equiv.Perm P) (h : P→Fiber F) (f : P×F→ℂ)
    (x : P) (a : F) :
    (blockShift π h *ᵥ f) (x,a)=(h x *ᵥ (fun b=>f (π x,b))) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,blockShift]
  rw [Finset.sum_eq_single (π x)]
  · simp
  · intro z hz hne
    simp [hne]
  · simp

theorem blockShift_norm_le (π : Equiv.Perm P) (h : P→Fiber F)
    (r : ℝ) (hr:0≤r) (hh:∀x,‖h x‖≤r) : ‖blockShift π h‖≤r := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hr (norm_nonneg _))
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  have hreindex : (∑ p : P, r^2 * ∑ b : F, ‖x (π p,b)‖^2) =
      ∑ p : P, r^2 * ∑ b : F, ‖x (p,b)‖^2 := by
    exact Fintype.sum_equiv π _ _ (fun _=>rfl)
  rw [←hreindex]
  apply Finset.sum_le_sum
  intro p hp
  let y : EuclideanSpace ℂ F := (WithLp.equiv 2 (F→ℂ)).symm (fun b=>x (π p,b))
  have hy := Matrix.l2_opNorm_mulVec (h p) y
  have hy' := hy.trans (mul_le_mul_of_nonneg_right (hh p) (norm_nonneg y))
  have hy2 : ‖(WithLp.equiv 2 (F→ℂ)).symm (h p*ᵥ (fun b=>y b))‖^2 ≤
      r^2*‖y‖^2 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hy' 2
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2] at hy2
  change (∑ b : F, ‖(Matrix.toEuclideanLin (blockShift π h) x) (p,b)‖^2) ≤_
  simp only [Matrix.toEuclideanLin_apply]
  change (∑ b : F, ‖(blockShift π h *ᵥ (fun j=>x j)) (p,b)‖^2) ≤_
  simp_rw [blockShift_mulVec]
  exact hy2

#print axioms blockShift_norm_le
#print axioms blockShift_mul
#print axioms blockShift_star
#print axioms blockShift_unitaryL
#print axioms blockShift_unitaryR
#print axioms blockShift_mulVec
end
end XuGap.ActualU1BlockShiftU01

-- Explicit audit-only public helper reports; original proof bodies unchanged.
#print axioms XuGap.ActualU1BlockShiftU01.blockShift_one
#print axioms XuGap.ActualU1BlockShiftU01.blockShift_sub
