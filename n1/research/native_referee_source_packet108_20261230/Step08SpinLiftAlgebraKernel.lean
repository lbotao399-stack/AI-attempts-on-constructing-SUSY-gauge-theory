import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
namespace Paper
open Matrix Complex
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact reflection/quarter algebra from Clifford and charge identities,
without any continuum rotation assumption. -/
theorem clifford_reflection_quarter_algebra (C P G : Matrix n n ℂ)
    (hP2 : P*P=1) (hG2 : G*G=1) (hGP : G*P=-(P*G))
    (hPt : Pᵀ=P) (hPC : P*C=C*P) (hGC : Gᵀ*C=-(C*G)) :
    let S := I • (P*G)
    let R := I • P
    S*S=1 ∧ Sᵀ*C*S=C ∧ S*P*S= -P ∧ S*G*S= -G ∧
      Rᵀ*C*R= -C ∧ Rᵀ*(C*P)*R= -(C*P) ∧ Rᵀ*(C*G)*R=C*G := by
  dsimp only
  have hS2 : (I • (P*G))*(I • (P*G))=1 := by
    rw [smul_mul_smul_comm,I_mul_I,neg_smul,one_smul]
    have e : (P*G)*(P*G)= -1 := by
      calc
        _ = P*(G*P)*G := by noncomm_ring
        _ = _ := by rw [hGP,mul_neg,neg_mul,← mul_assoc,hP2,one_mul,hG2]
    rw [e,neg_neg]
  have hSt : (I • (P*G))ᵀ*C= C*(I • (P*G)) := by
    rw [transpose_smul,transpose_mul,hPt,smul_mul_assoc,mul_smul_comm,mul_assoc,hPC,
      ← mul_assoc,hGC,neg_mul]
    congr 1
    rw [mul_assoc,hGP, mul_neg,neg_neg]
  have hSp : (I • (P*G))*P= -(P*(I • (P*G))) := by
    rw [smul_mul_assoc,mul_smul_comm,mul_assoc,hGP,mul_neg,smul_neg]
  have hSg : (I • (P*G))*G= -(G*(I • (P*G))) := by
    rw [smul_mul_assoc,mul_smul_comm,mul_assoc P G G,hG2,mul_one,
      ← mul_assoc G P G,hGP,neg_mul,mul_assoc P G G,hG2,mul_one,smul_neg,neg_neg]
  have hR2 : (I • P)*(I • P)= -1 := by
    rw [smul_mul_smul_comm,I_mul_I,neg_smul,one_smul,hP2]
  have hRt : (I • P)ᵀ*C=C*(I • P) := by
    rw [transpose_smul,hPt,smul_mul_assoc,hPC,mul_smul_comm]
  have hRP : (I • P)*P=P*(I • P) := by rw [smul_mul_assoc,mul_smul_comm]
  have hRG : (I • P)*G= -(G*(I • P)) := by
    rw [smul_mul_assoc,mul_smul_comm,hGP,smul_neg,neg_neg]
  refine ⟨hS2,?_,?_,?_,?_,?_,?_⟩
  · rw [hSt,mul_assoc,hS2,mul_one]
  · rw [hSp,neg_mul,mul_assoc,hS2,mul_one]
  · rw [hSg,neg_mul,mul_assoc,hS2,mul_one]
  · rw [hRt,mul_assoc,hR2,mul_neg,mul_one]
  · rw [← mul_assoc,hRt,mul_assoc C,hRP,← mul_assoc C P,mul_assoc,hR2,mul_neg,mul_one]
  · rw [← mul_assoc,hRt,mul_assoc C,hRG,mul_neg,neg_mul,
      ← mul_assoc C G,mul_assoc,hR2,mul_neg,mul_one,neg_neg]

/-- Other Clifford generators anticommute with both factors of S, hence
commute with S and are unchanged by the reflection. -/
theorem clifford_reflection_other_gamma (P G H : Matrix n n ℂ)
    (hS2 : (I•(P*G))*(I•(P*G))=1)
    (hGH : G*H=-(H*G)) (hPH : P*H=-(H*P)) :
    (I•(P*G))*H*(I•(P*G))=H := by
  have h : (I•(P*G))*H=H*(I•(P*G)) := by
    rw [smul_mul_assoc,mul_smul_comm,mul_assoc,hGH,mul_neg,← mul_assoc,hPH,neg_mul,neg_neg,mul_assoc]
  rw [h,mul_assoc,hS2,mul_one]

#print axioms clifford_reflection_quarter_algebra
#print axioms clifford_reflection_other_gamma
end
end Paper
