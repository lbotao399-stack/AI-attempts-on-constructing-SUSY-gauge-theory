import XuGap.ZeroModeBlocks

/-!
# Point masses and overlaps from the original zero projection
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap

variable {n : ℕ} {D K : CBlock (FullSlot n)}

def lineBlock (K : CBlock (FullSlot n)) (p q : MajoranaPairs n) : CBlock (Fin 2) :=
  K.submatrix (lineIndex p) (lineIndex q)

def lineMass (K : CBlock (FullSlot n)) (p : MajoranaPairs n) :=
  (lineBlock K p p 0 0).re

def lineOverlap (K : CBlock (FullSlot n)) (p q : MajoranaPairs n) :=
  Complex.normSq (lineBlock K p q 0 0) + Complex.normSq (lineBlock K p q 0 1)

theorem lineOverlap_nonneg (K : CBlock (FullSlot n)) (p q : MajoranaPairs n) :
    0 ≤ lineOverlap K p q :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

variable [NeZero n]

theorem plusKernel.flip (k : plusKernel D K) (p q : MajoranaPairs n) :
    lineBlock K q p = (lineBlock K p q)ᴴ := by
  ext i j
  exact k.entries _ _

theorem plusKernel.diagonal (k : plusKernel D K) (h : chargedOverlap D)
    (p : MajoranaPairs n) :
    lineBlock K p p = (lineMass K p : ℂ) • (1 : CBlock (Fin 2)) := by
  let B := lineBlock K p p
  have hd : conj (B 0 0) = B 0 0 := (k.entries _ _).symm
  have he : B 1 0 = conj (B 0 1) := k.entries _ _
  have hn : B 1 0 = -conj (B 0 1) := (k.blocks h p p).1
  have ht : B 1 1 = conj (B 0 0) := (k.blocks h p p).2
  have hz : B 1 0 = 0 := by linear_combination (he + hn) / 2
  have hz' : B 0 1 = 0 := by rw [hz, eq_comm] at he; exact (map_eq_zero _).mp he
  change B = ((B 0 0).re : ℂ) • (1 : CBlock (Fin 2))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.one_apply, hz, hz', ht, hd, Complex.conj_eq_iff_re.mp hd]

theorem plusKernel.block_norm (k : plusKernel D K) (h : chargedOverlap D)
    (p q : MajoranaPairs n) :
    lineBlock K p q * lineBlock K q p =
      (lineOverlap K p q : ℂ) • (1 : CBlock (Fin 2)) := by
  rw [k.flip p q]
  have ha : lineBlock K p q 1 0 = -conj (lineBlock K p q 0 1) := (k.blocks h p q).1
  have hb : lineBlock K p q 1 1 = conj (lineBlock K p q 0 0) := (k.blocks h p q).2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lineOverlap, Matrix.one_apply, Matrix.mul_apply,Fin.sum_univ_two,
      ha,hb,Complex.star_def, ← Complex.mul_conj] <;> ring

end XuGap

#print axioms XuGap.lineOverlap_nonneg
#print axioms XuGap.plusKernel.flip
#print axioms XuGap.plusKernel.diagonal
#print axioms XuGap.plusKernel.block_norm
