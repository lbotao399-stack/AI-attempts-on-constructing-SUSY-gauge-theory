import ParityRank.Tail
import Mathlib.Tactic.Module

/-! An exact cut kinetic multiplier between the two inverse rows. No inverse at height one. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace
variable {α ι : Type} [Fintype α] [Fintype ι]
variable [DecidableEq ι] {K D R L Γ : Matrix ι ι ℂ} {m : ℝ}

def kinetic (R D : Matrix ι ι ℂ) := -(R*D*(1-Dᴴ))

theorem mass_action (a : K * (D+(m:ℂ) • (1-D)) = 1-D) :
    K * D = (1 - (m:ℂ) • K) * (1-D) := by
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul]
  rw [Matrix.mul_add,Matrix.mul_smul] at a
  exact eq_sub_of_add_eq a

theorem between (mass : K * (D+(m:ℂ) • (1-D)) = 1-D)
    (r : R * (1-D) * (1-Dᴴ) = L) (c : R*K = K*R) (c' : L*K = K*L) :
    K * kinetic R D * Kᴴ = (m:ℂ) • (L*(K*Kᴴ)) - L*Kᴴ := by
  have e : K * (R * D * (1-Dᴴ)) =
      (1 - (m:ℂ) • K) * L := by
    have f : R * (1 - (m:ℂ) • K) = (1 - (m:ℂ) • K) * R := by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,Matrix.smul_mul,
        Matrix.mul_smul,c]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← c,Matrix.mul_assoc R K D,mass_action mass,
      ← Matrix.mul_assoc R,f,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc R,r]
  rw [kinetic,Matrix.mul_neg,e,Matrix.neg_mul,Matrix.sub_mul,Matrix.one_mul,
    Matrix.smul_mul,Matrix.sub_mul,Matrix.smul_mul,neg_sub,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc L K,c',Matrix.mul_assoc]

theorem antisymmetric_part
    (mass : K * (D+(m:ℂ) • (1-D)) = 1-D)
    (mirror : K + Kᴴ = (2 * (m:ℂ)) • (K*Kᴴ))
    (r : R * (1-D) * (1-Dᴴ) = L) (c : R*K=K*R) (l : L*K=K*L) :
    (2:ℂ) • (K * kinetic R D * Kᴴ) = L*K - L*Kᴴ := by
  have s := congrArg (fun M => L * M) mirror
  simp only [Matrix.mul_add,Matrix.mul_smul] at s
  rw [between mass r c l]
  rw [smul_sub,smul_smul,← s]
  module

theorem off_diagonal (F G : Matrix α ι ℂ)
    (e : (2:ℂ) • (K * kinetic R D * Kᴴ) = L*K - L*Kᴴ)
    (c : Kᴴ = Γ*K*Γ) (l : L*Γ=Γ*L)
    (hf : F*Γ = -F) (hg : Γ*Gᴴ = Gᴴ) :
    F*L*K*Gᴴ = (F*K) * kinetic R D * (G*K)ᴴ := by
  have h : F * (L*Kᴴ) * Gᴴ = -(F*L*K*Gᴴ) := by
    rw [c,Matrix.mul_assoc Γ K,← Matrix.mul_assoc L,l, ← Matrix.mul_assoc F,← Matrix.mul_assoc F Γ,hf]
    simp only [Matrix.mul_assoc,Matrix.neg_mul,hg]
  have a := congrArg (fun M => F*M*Gᴴ) e
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,h] at a
  rw [← Matrix.mul_assoc F L,sub_neg_eq_add,← two_smul ℂ] at a
  rw [smul_right_inj (by norm_num : (2:ℂ) ≠ 0)] at a
  rw [← a,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

#print axioms ParityRank.kinetic
#print axioms ParityRank.mass_action
#print axioms ParityRank.between
#print axioms ParityRank.antisymmetric_part
#print axioms ParityRank.off_diagonal

end ParityRank
end
