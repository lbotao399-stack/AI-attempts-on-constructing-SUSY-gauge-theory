Exact strict pinned Lean v4.32 trust-zero warningsAsError, olean, two standard-three-axiom reports. For real C, C²=−1, Dᵀ C=C D implies D* same selfdual; D is complex combination H+iG of Hermitian selfdual matrices. This is the actual real charge structure needed for extending author's normal-only Pfaffian-square by polynomial line; lemma replacing normality itself still being replayed. Exact source/log:
f097305ba165b80c39fe8c49364a6d4e6773c1e212e4d8a665eb9235f57c4b52  t06-uv20/donor/Step08SelfdualDecomposition.lean
a68534299f2a3170a8da3230f01d8eb9a52c7a300ba44c7b899e653bdacba932  t06-uv20/donor/Step08SelfdualDecomposition.olean
46909cf246db87a7b5e2615fff1267fd18ce191409dce4174f99d99a40c2384d  t06-uv20/donor/step08-selfdual-decomposition-replay.log
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic
namespace Paper
open Matrix Complex
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real charge matrix with square -1 sends a selfdual matrix's adjoint
to the same selfdual complex linear subspace. -/
theorem real_charge_selfdual_star (C D : Matrix n n ℂ)
    (hCr : C.map star = C) (hC2 : C*C = -1) (h : Dᵀ*C=C*D) :
    (star D)ᵀ*C=C*star D := by
  have he := congrArg (fun A : Matrix n n ℂ => A.map star) h
  change (starRingEnd ℂ).mapMatrix (Dᵀ*C) =
    (starRingEnd ℂ).mapMatrix (C*D) at he
  rw [map_mul,map_mul] at he
  change star D * C.map star = C.map star * (star D)ᵀ at he
  rw [hCr] at he
  have h1 := congrArg (fun X : Matrix n n ℂ => C*X) he
  simp only [← mul_assoc,hC2,neg_mul,one_mul] at h1
  have h2 := congrArg (fun X : Matrix n n ℂ => X*C) h1
  change ((C*star D)*C)*C = (-(star D)ᵀ)*C at h2
  rw [mul_assoc (C*star D),hC2,mul_neg,mul_one,neg_mul] at h2
  exact neg_injective h2.symm

/-- Every real-charge selfdual matrix has Hermitian selfdual real and imaginary
parts. The original complex matrix need not be normal. -/
theorem real_charge_selfdual_hermitian_parts (C D : Matrix n n ℂ)
    (hCr : C.map star = C) (hC2 : C*C = -1) (h : Dᵀ*C=C*D) :
    ∃ H G : Matrix n n ℂ, IsSelfAdjoint H ∧ IsSelfAdjoint G ∧
      Hᵀ*C=C*H ∧ Gᵀ*C=C*G ∧ D=H+I•G := by
  have hs := real_charge_selfdual_star C D hCr hC2 h
  let H := (1/2:ℂ) • (D+star D)
  let G := (-I/2:ℂ) • (D-star D)
  refine ⟨H,G,?_,?_,?_,?_,?_⟩
  · change star H=H
    simp [H,star_smul,add_comm]
  · change star G=G
    dsimp [G]
    rw [star_smul,star_sub,star_star]
    have e : star (-I/2:ℂ)= -(-I/2:ℂ) := by simp; ring
    rw [e,neg_smul,← smul_neg,neg_sub]
  · dsimp [H]
    rw  [transpose_add,Matrix.smul_mul,add_mul,h,hs,Matrix.mul_smul,mul_add]
  · dsimp [G]
    rw  [transpose_sub,Matrix.smul_mul,sub_mul,h,hs,Matrix.mul_smul,mul_sub]
  · dsimp [H,G]
    rw [smul_smul,show I*(-I/2:ℂ)=(1/2:ℂ) by
      rw [← mul_div_assoc, mul_neg, I_mul_I, neg_neg]]
    module

#print axioms real_charge_selfdual_star
#print axioms real_charge_selfdual_hermitian_parts
end
end Paper
'Paper.real_charge_selfdual_star' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.real_charge_selfdual_hermitian_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
