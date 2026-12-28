import XuGap.OrthonormalModes

/-!
# Basis-independent zero projection and the compressed determinant
-/

noncomputable section
open Matrix Module
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}
    {E : Matrix (FullSlot n) FourModes ℂ}

theorem modeFrame.null (e : modeFrame D E) : D * E = 0 := by
  ext i j
  exact congrFun (e.modes j) i

theorem modeFrame.plus (e : modeFrame D E)
    (hp : ∀ v, D *ᵥ v = 0 → spinGrade n *ᵥ v = v) : spinGrade n * E = E := by
  ext i j
  exact congrFun (hp _ (e.modes j)) i

theorem modeFrame.kernel (e : modeFrame D E)
    (hp : ∀ v, D *ᵥ v = 0 → spinGrade n *ᵥ v = v) : plusKernel D (E * Eᴴ) where
  self := by rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  plus := by rw [← Matrix.mul_assoc, e.plus hp]
  null := by rw [← Matrix.mul_assoc, e.null, Matrix.zero_mul]
  fixes v hv := by
    obtain ⟨w,rfl⟩ := e.span v hv
    rw [mulVec_mulVec, Matrix.mul_assoc, e.gram, Matrix.mul_one]

theorem plusKernel.unique (k : plusKernel D K) {L : CBlock (FullSlot n)}
    (l : plusKernel D L) : K = L := by
  have he {A B : CBlock (FullSlot n)} (a : plusKernel D A) (b : plusKernel D B) : A * B = B := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec]
    exact a.fixes _ (by rw [mulVec_mulVec, b.null, zero_mulVec])
  have ht := congrArg star (he k l)
  rw [Matrix.star_mul,l.self,k.self,he l k] at ht
  exact ht

theorem plusKernel.pure (k : plusKernel D K) (v : FullSlot n → ℂ)
    (hv : D *ᵥ v = 0) : spinGrade n *ᵥ v = v := by
  conv_lhs => rhs; rw [← k.fixes v hv]
  rw [mulVec_mulVec,k.plus,k.fixes v hv]

theorem plusKernel.frame_eq (k : plusKernel D K) (e : modeFrame D E) : K = E * Eᴴ :=
  k.unique (e.kernel k.pure)

theorem plusKernel.trace_four (k : plusKernel D K)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4) : K.trace = 4 := by
  obtain ⟨E,e⟩ := modeFrame_exists hd
  rw [k.frame_eq e, trace_mul_comm, e.gram, trace_one]
  norm_num [FourModes]

theorem plusKernel.gram_det (k : plusKernel D K) (h : chargedOverlap D)
    (e : modeFrame D E) {m : MajoranaPairs n → ℝ} (hm : plusWeight m) :
    (pairPencil D m).det = (Eᴴ * pairDiag m * E).det * (D+K).det := by
  have h₀ : K = E * Eᴴ := k.frame_eq e
  rw [k.pencil_det h hm]
  congr 1
  rw [h₀, ← Matrix.mul_assoc, det_one_add_mul_comm, ← Matrix.mul_assoc,
    Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, e.gram]
  simp

end XuGap

#print axioms XuGap.modeFrame.null
#print axioms XuGap.modeFrame.plus
#print axioms XuGap.modeFrame.kernel
#print axioms XuGap.plusKernel.unique
#print axioms XuGap.plusKernel.pure
#print axioms XuGap.plusKernel.frame_eq
#print axioms XuGap.plusKernel.trace_four
#print axioms XuGap.plusKernel.gram_det
