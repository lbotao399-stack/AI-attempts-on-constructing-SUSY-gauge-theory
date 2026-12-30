import Factor

/-! Chiral zero modes of the actual Pauli half-overlap. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.Fock
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexOrder
attribute [local instance] opCStarAlgebra
namespace Actual1655.Spectral

variable {I : Type} [LinearOrder I] [Fintype I]

def gramPair (D B : Op I) := star D * D + star B * B

omit [LinearOrder I] in
theorem gram_kernel (D B : Op I) :
    (gramPair D B).mulVecLin.ker = D.mulVecLin.ker ⊓ B.mulVecLin.ker := by
  ext v
  simp only [Submodule.mem_inf,LinearMap.mem_ker,Matrix.mulVecLin_apply,
    gramPair,Matrix.add_mulVec,← Matrix.mulVec_mulVec]
  constructor
  · intro h
    have h' := congrArg (fun w => star v ⬝ᵥ w) h
    rw [dotProduct_add,dotProduct_zero,Matrix.dotProduct_mulVec _ (star D),Matrix.dotProduct_mulVec _ (star B),
      Matrix.star_eq_conjTranspose,Matrix.star_eq_conjTranspose,
      ← Matrix.star_mulVec,← Matrix.star_mulVec,
      add_eq_zero_iff_of_nonneg (dotProduct_star_self_nonneg _) (dotProduct_star_self_nonneg _),
      dotProduct_star_self_eq_zero,dotProduct_star_self_eq_zero] at h'
    exact h'
  · rintro ⟨h,k⟩
    rw [h,k,Matrix.mulVec_zero,Matrix.mulVec_zero,zero_add]

omit [LinearOrder I] in
theorem gram_dual (D C : Op I) (n : star D * D = D * star D)
    (hd : Dᵀ * C = C * D) (hs : (star D)ᵀ * C = C * star D) :
    (star D * D)ᵀ * C = C * (star D * D) := by
  rw [Matrix.transpose_mul,mul_assoc,hs,← mul_assoc,hd,mul_assoc,← n]

theorem gram_even [Nonempty I] (D B C : Op I) (ori : pf C Finset.univ = 1)
    (hd : (star D * D)ᵀ * C = C * (star D * D))
    (hb : (star B * B)ᵀ * C = C * (star B * B)) :
    Even (Module.finrank ℂ (D.mulVecLin.ker ⊓ B.mulVecLin.ker : Submodule ℂ (I → ℂ))) := by
  have hsa : star (gramPair D B) = gramPair D B := by
    rw [gramPair,star_add,star_mul,star_mul,star_star,star_star]
  have dual : (gramPair D B)ᵀ * C = C * gramPair D B := by
    rw [gramPair,Matrix.transpose_add,add_mul,hd,hb,mul_add]
  obtain ⟨V,z,hz⟩ := normal_diag (gramPair D B) (by rw [hsa])
  have cnt := normal_diag_count _ V z hz 0
  rw [zero_smul,sub_zero,gram_kernel] at cnt
  rw [cnt]
  exact mode_even _ _ V z hz dual ori 0

variable {N : Side}

theorem gamma_dual (e : Order N) (U : Bkg N) :
    (gamma e U)ᵀ * blockCharge false (N.val^4) =
      blockCharge false (N.val^4) * gamma e U := by
  have a : gradingᵀ * (spinJ * grading) = (spinJ * grading) * grading := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [Matrix.mul_apply,SpinIdx,Fin.sum_univ_succ,spinJ,grading]
  rw [← charge_flat e,gamma]
  change pull e ((spin N Slot grading)ᵀ) * pull e (realCharge N) =
    pull e (realCharge N) * pull e (spin N Slot grading)
  simp only [pull_mul,spin,jump_replicate,realCharge,transpose_kron,Matrix.transpose_one,
    mul_neg,neg_mul,op_kron_mul,one_mul,a]

theorem adjoint_dual (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60)) :
    (star (dir e U))ᵀ * blockCharge false (N.val^4) =
      blockCharge false (N.val^4) * star (dir e U) := by
  obtain ⟨sq,ch⟩ := actual_chir e U h
  have eq : star (dir e U) = gamma e U * (dir e U * gamma e U) := by
    rw [ch,← mul_assoc,sq,one_mul]
  rw [eq,Matrix.transpose_mul,Matrix.transpose_mul,mul_assoc,gamma_dual,
    ← mul_assoc,mul_assoc _ _ (blockCharge false _),actual_dual e U h,
    ← mul_assoc,gamma_dual]
  simp only [mul_assoc]

def chiralKernel (e : Order N) (U : Bkg N) (a : ℂ) :=
  (dir e U).mulVecLin.ker ⊓ (gamma e U - a • 1).mulVecLin.ker

def chiralDim (e : Order N) (U : Bkg N) (a : ℂ) := Module.finrank ℂ (chiralKernel e U a)

theorem chiral_even (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (a : ℂ) : Even (chiralDim e U a) := by
  have hp := N.property
  letI : Nonempty (Slots (N.val^4)) := ⟨⟨0,by positivity⟩⟩
  have sa : star (gamma e U) = gamma e U := by
    rw [gamma,pull_star,(rotated axes U).chirSA.star_eq]
  have dual (b : ℂ) : (gamma e U - b • 1)ᵀ * blockCharge false (N.val^4) =
      blockCharge false (N.val^4) * (gamma e U - b • 1) := by
    rw [Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one,sub_mul,
      gamma_dual,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  unfold chiralDim chiralKernel
  refine gram_even _ _ _ (orientation n (by rw [even]))
    (gram_dual _ _ (actual_normal e U h) (actual_dual e U h) (adjoint_dual e U h))
    (gram_dual _ _ ?_ (dual a) ?_)
  · rw [star_sub,star_smul,star_one,sa]
    simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
    module
  · rw [star_sub,star_smul,star_one,sa]
    exact dual _

theorem chiral_mem (e : Order N) (U : Bkg N) (a : ℂ) (v : Slots (N.val^4) → ℂ) :
    v ∈ chiralKernel e U a ↔ dir e U *ᵥ v = 0 ∧ gamma e U *ᵥ v = a • v := by
  simp only [chiralKernel,Submodule.mem_inf,LinearMap.mem_ker,Matrix.mulVecLin_apply,
    Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero]

theorem chiral_sum (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60)) :
    chiralKernel e U 1 ⊔ chiralKernel e U (-1) = (dir e U).mulVecLin.ker := by
  apply le_antisymm (sup_le inf_le_left inf_le_left)
  intro v hv
  change dir e U *ᵥ v = 0 at hv
  obtain ⟨sq,ch⟩ := actual_chir e U h
  have hs := congrArg (fun M => M *ᵥ v) (actual_gw e U h)
  rw [Matrix.add_mulVec,Matrix.add_mulVec,← actual_normal e U h,← Matrix.mulVec_mulVec,
      hv,Matrix.mulVec_zero,zero_add,zero_add] at hs
  have hd : dir e U *ᵥ (gamma e U *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec,ch,← Matrix.mulVec_mulVec,hs,Matrix.mulVec_zero]
  have hg : gamma e U *ᵥ (gamma e U *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec,sq,Matrix.one_mulVec]
  apply Submodule.mem_sup.mpr
  refine ⟨(1/2:ℂ) • (v + gamma e U *ᵥ v), ?_, (1/2:ℂ) • (v - gamma e U *ᵥ v), ?_, ?_⟩
  · rw [chiral_mem,Matrix.mulVec_smul,Matrix.mulVec_add,hv,hd,zero_add,smul_zero,
        Matrix.mulVec_smul,Matrix.mulVec_add,hg,one_smul,add_comm]
    exact ⟨rfl,rfl⟩
  · rw [chiral_mem,Matrix.mulVec_smul,Matrix.mulVec_sub,hv,hd,sub_zero,smul_zero,
        Matrix.mulVec_smul,Matrix.mulVec_sub,hg,neg_one_smul,← smul_neg,neg_sub]
    exact ⟨rfl,rfl⟩
  · module

theorem chiral_split (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60)) :
    kernelDim U 0 = chiralDim e U 1 + chiralDim e U (-1) := by
  have bot : chiralKernel e U 1 ⊓ chiralKernel e U (-1) = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    rw [Submodule.mem_inf,chiral_mem,chiral_mem,one_smul,neg_one_smul] at hv
    have he := hv.1.2.symm.trans hv.2.2
    funext i
    exact CharZero.eq_neg_self_iff.mp (congrFun he i)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (chiralKernel e U 1) (chiralKernel e U (-1))
  rw [chiral_sum e U h,bot,finrank_bot,add_zero] at hr
  rw [← dim_eq e U 0,dim,zero_smul,sub_zero]
  exact hr

def chiralDifference (e : Order N) (U : Bkg N) : ℤ :=
  (chiralDim e U 1 : ℤ) - chiralDim e U (-1)

/-- A signed dimension difference. No index theorem or flux label enters. -/
theorem chiral_difference_even (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) :
    Even (chiralDifference e U) := by
  obtain ⟨i,hi⟩ := chiral_even e U h n even 1
  obtain ⟨j,hj⟩ := chiral_even e U h n even (-1)
  refine ⟨(i : ℤ) - j, ?_⟩
  rw [chiralDifference,hi,hj]
  omega

theorem chiral_half (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60)) :
    (kernelDim U 0 : ℤ) / 2 - chiralDifference e U / 2 = chiralDim e U (-1) := by
  rw [chiralDifference,chiral_split e U h]
  omega

theorem chiral_parity (e : Order N) (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) :
    (kernelDim U 0 : ℤ) / 2 % 2 = chiralDifference e U / 2 % 2 := by
  obtain ⟨j,hj⟩ := chiral_even e U h n even (-1)
  rw [chiralDifference,chiral_split e U h,hj]
  omega

#print axioms gram_kernel
#print axioms gram_dual
#print axioms gram_even
#print axioms gamma_dual
#print axioms adjoint_dual
#print axioms chiral_even
#print axioms chiral_mem
#print axioms chiral_sum
#print axioms chiral_split
#print axioms chiral_difference_even
#print axioms chiral_half
#print axioms chiral_parity
end Actual1655.Spectral
