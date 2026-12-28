import XuGap.KernelFill
import XuGap.KernelMate

/-!
# Quaternionic symmetry of the entire zero projection
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}

theorem plusKernel.real (k : plusKernel D K) (h : chargedOverlap D) :
    respectsJ (spinReal n) K := by
  have he : K * (spinReal n * barBlock K) = spinReal n * barBlock K := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec]
    apply k.fixes
    have hz : barBlock (0 : CBlock (FullSlot n)) = 0 := by ext; simp [barBlock]
    rw [mulVec_mulVec, ← mul_assoc, h.reality, mul_assoc, ← barBlock_mul, k.null,
      hz, mul_zero, zero_mulVec]
  have ht : Kᵀ = barBlock K := by rw [← barBlock_star_transpose, k.self]
  have hb : (barBlock K)ᵀ = K := by rw [← ht,transpose_transpose]
  have ht' := congrArg transpose he
  rw [transpose_mul,transpose_mul, hb, spinReal_transpose, ht, mul_neg,
    neg_mul, neg_inj, mul_assoc, he] at ht'
  exact ht'.symm

theorem plusKernel.mates (k : plusKernel D K) (h : chargedOverlap D)
    (v : FullSlot n → ℂ) : K *ᵥ kernelMate v = kernelMate (K *ᵥ v) := by
  rw [kernelMate,mulVec_mulVec,k.real h,← mulVec_mulVec,kernelMate]
  funext i
  simp [barBlock, mulVec, dotProduct]

theorem plusKernel.entries (k : plusKernel D K) (i j : FullSlot n) :
    K j i = conj (K i j) := by
  exact congrArg (fun A : CBlock (FullSlot n) => A j i) k.self.symm

def lineIndex (p : MajoranaPairs n) (a : Fin 2) := pairOrder n (p,a)

theorem mate_of_slot (q : MajoranaPairs n) :
    kernelMate (Pi.single (lineIndex q 1) 1) = Pi.single (lineIndex q 0) 1 := by
  funext i
  obtain ⟨⟨p,a⟩,rfl⟩ := (pairOrder n).surjective i
  obtain ⟨h₀,h₁⟩ := mate_line p (Pi.single (lineIndex q 1) 1)
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · change pairRead p (kernelMate (Pi.single (lineIndex q 1) 1)) 0 = _
    rw [h₀]
    simp [lineIndex,pairRead,Pi.single_apply]
  · change pairRead p (kernelMate (Pi.single (lineIndex q 1) 1)) 1 = _
    rw [h₁]
    simp [lineIndex,pairRead,Pi.single_apply]

theorem plusKernel.blocks (k : plusKernel D K) (h : chargedOverlap D)
    (p q : MajoranaPairs n) :
    K (lineIndex p 1) (lineIndex q 0) = -conj (K (lineIndex p 0) (lineIndex q 1)) ∧
    K (lineIndex p 1) (lineIndex q 1) = conj (K (lineIndex p 0) (lineIndex q 0)) := by
  obtain ⟨ha,hb⟩ := mate_line p (K *ᵥ Pi.single (lineIndex q 1) 1)
  rw [← k.mates h,mate_of_slot] at ha hb
  simp only [pairRead,mulVec_single_one] at ha hb
  exact ⟨hb, by rw [show K (lineIndex p 0) (lineIndex q 0) =
    conj (K (lineIndex p 1) (lineIndex q 1)) from ha,starRingEnd_self_apply]⟩

end XuGap

#print axioms XuGap.plusKernel.real
#print axioms XuGap.plusKernel.mates
#print axioms XuGap.plusKernel.entries
#print axioms XuGap.mate_of_slot
#print axioms XuGap.plusKernel.blocks
