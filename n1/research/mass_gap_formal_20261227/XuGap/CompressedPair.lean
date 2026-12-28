import XuGap.KernelFloor

/-!
# Exact polarization bound for the two chiral insertions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

open Matrix
open scoped ComplexOrder Matrix

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}

/-- Equation (3) in gap_twisted_pair_dec27. -/
def compressedPair (A B : Matrix ι ι ℂ) :=
  A.trace / 2 * (B.trace / 2) - (A * B).trace / 2

variable (P : KernelPairing ι)

theorem KernelPairing.nonnegative (h : A.PosSemidef) (k : B.PosSemidef)
    (c : ∀ x, A *ᵥ P.J x = P.J (A *ᵥ x)) :
    0 ≤ compressedPair A B := by
  classical
  have t := kernel_trace_mul_nonneg (P.complement h c) k
  rw [sub_mul,Matrix.smul_mul,one_mul,trace_sub,trace_smul,smul_eq_mul] at t
  apply kernel_cancel (show (0:ℂ) < 2 by norm_num)
  unfold compressedPair
  convert t using 1
  ring

variable {F G : Matrix (Fin 4) (Fin 4) ℂ} {r s : ℝ}

theorem compressed_shift :
    let U := F - (r:ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
    let V := G - (s:ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
    compressedPair F G - 2*r*s = compressedPair U V +
      ((s:ℂ)*U.trace + (r:ℂ)*V.trace)/2 := by
  simp only [compressedPair,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    trace_sub,trace_smul,smul_eq_mul,trace_one,Fintype.card_fin]
  push_cast
  ring

variable (Q : KernelPairing (Fin 4))

theorem KernelPairing.lower (a : 0 ≤ r) (b : 0 ≤ s)
    (h : (F - (r:ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)).PosSemidef)
    (k : (G - (s:ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)).PosSemidef)
    (c : ∀ x, F *ᵥ Q.J x = Q.J (F *ᵥ x)) :
    (2:ℂ)*r*s ≤ compressedPair F G := by
  rw [← sub_nonneg,compressed_shift]
  refine add_nonneg (Q.nonnegative h k (Q.shift c r)) ?_
  apply kernel_cancel (show (0:ℂ) < 2 by norm_num)
  rw [mul_div_cancel₀ _ (show (2:ℂ) ≠ 0 by norm_num)]
  exact add_nonneg (mul_nonneg (Complex.zero_le_real.mpr b) (kernel_trace_nonneg h))
    (mul_nonneg (Complex.zero_le_real.mpr a) (kernel_trace_nonneg k))

theorem KernelPairing.positive (h : F.PosDef) (k : G.PosDef)
    (c : ∀ x, F *ᵥ Q.J x = Q.J (F *ᵥ x)) :
    0 < compressedPair F G := by
  obtain ⟨i,hi,hf⟩ := kernel_least_positive h
  obtain ⟨j,hj,hg⟩ := kernel_least_positive k
  exact lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num) (Complex.zero_lt_real.mpr hi)) (Complex.zero_lt_real.mpr hj))
    (Q.lower hi.le hj.le hf hg c)

theorem compressed_unit :
    compressedPair (1 : Matrix (Fin 4) (Fin 4) ℂ) 1 = 2 := by
  norm_num [compressedPair,trace_one]


#print axioms XuGap.KernelPairing.nonnegative
#print axioms XuGap.compressed_shift
#print axioms XuGap.KernelPairing.lower
#print axioms XuGap.KernelPairing.positive
#print axioms XuGap.compressed_unit

end XuGap
