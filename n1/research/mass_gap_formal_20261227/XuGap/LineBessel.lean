import XuGap.LineGram

/-!
# Exact row identity on all original spin pairs
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}

theorem plusKernel.gram_entry (k : plusKernel D K) (i : FullSlot n) :
    (K i i).re = ∑ j, Complex.normSq (K i j) := by
  have he : (K * K) i i = K i i := by rw [k.square]
  rw [Matrix.mul_apply] at he
  have hv : (∑ j, (Complex.normSq (K i j) : ℂ)) = K i i := by
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro j _
    rw [k.entries i j, Complex.mul_conj]
  rw [← Complex.ofReal_sum] at hv
  exact (congrArg Complex.re hv).symm

theorem plusKernel.bessel (k : plusKernel D K) (p : MajoranaPairs n) :
    ∑ q, lineOverlap K p q = lineMass K p := by
  change _ = (K (lineIndex p 0) (lineIndex p 0)).re
  conv_rhs => rw [k.gram_entry, ← (pairOrder n).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  rw [Fin.sum_univ_two]
  rfl

theorem plusKernel.mass_nonneg (k : plusKernel D K) (p : MajoranaPairs n) :
    0 ≤ lineMass K p := by
  rw [← k.bessel]
  exact Finset.sum_nonneg fun _ _ => lineOverlap_nonneg _ _ _

theorem plusKernel.overlap_le (k : plusKernel D K) (p q : MajoranaPairs n) :
    lineOverlap K p q ≤ lineMass K p := by
  rw [← k.bessel]
  exact Finset.single_le_sum (f := lineOverlap K p) (fun x _ => lineOverlap_nonneg K p x) (Finset.mem_univ q)

theorem plusKernel.overlap_comm (k : plusKernel D K) (h : chargedOverlap D)
    (p q : MajoranaPairs n) : lineOverlap K q p = lineOverlap K p q := by
  have ht := congrArg trace (k.block_norm h q p)
  rw [trace_mul_comm, k.block_norm h p q] at ht
  simp [trace_smul, trace_one] at ht
  exact ht.symm

theorem plusKernel.block_zero (k : plusKernel D K) (h : chargedOverlap D)
    {p : MajoranaPairs n} (hp : lineMass K p = 0) (q : MajoranaPairs n) :
    lineBlock K p q = 0 := by
  have hz : lineOverlap K p q = 0 :=
    le_antisymm ((k.overlap_le p q).trans_eq hp) (lineOverlap_nonneg _ _ _)
  obtain ⟨ha,hb⟩ := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _)).mp hz
  have ha' : lineBlock K p q 0 0 = 0 := Complex.normSq_eq_zero.mp ha
  have hb' : lineBlock K p q 0 1 = 0 := Complex.normSq_eq_zero.mp hb
  have ht : lineBlock K p q 1 0 = -conj (lineBlock K p q 0 1) := (k.blocks h p q).1
  have hs : lineBlock K p q 1 1 = conj (lineBlock K p q 0 0) := (k.blocks h p q).2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha',hb',ht,hs]

end XuGap

#print axioms XuGap.plusKernel.gram_entry
#print axioms XuGap.plusKernel.bessel
#print axioms XuGap.plusKernel.mass_nonneg
#print axioms XuGap.plusKernel.overlap_le
#print axioms XuGap.plusKernel.overlap_comm
#print axioms XuGap.plusKernel.block_zero
