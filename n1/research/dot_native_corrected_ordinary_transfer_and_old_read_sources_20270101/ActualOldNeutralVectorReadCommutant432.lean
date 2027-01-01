import ActualOldWeylEvenFlipReadCommutant432

/-! Literal original neutral particle-hole four-vector reading:
upper-right native Weyl gamma blocks, the proof basis in Lifts
(1). Proper even axis flips distinguish all four vector chars;
proper compensated permutations equate diagonals. The actual
complete source covariance supplies these finite intertwiner
receipts. Source-only. -/
noncomputable section
namespace XuGap
open ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix

def actualOldNeutralVectorRead432 (μ:Fin 4):
    Matrix (Fin 2) (Fin 2) ℂ:=
  (Complex.I/2) • (fun a b=>gammaSpin μ
    (actualOldWeylSlot432 false a) (actualOldWeylSlot432 true b))

/-- These are the actual four upper-right gamma blocks,
not a substitute vector representation. Their Hilbert-Schmidt
Gram is diagonal 1/2 as in the original short wave reading. -/
theorem actualOldNeutralVectorGram432 (μ ν:Fin 4):
    (∑a:Fin 2,∑b:Fin 2,star (actualOldNeutralVectorRead432 μ a b)*
      actualOldNeutralVectorRead432 ν a b) =
      if μ=ν then (1/2:ℂ) else 0:=by
  have hI2 : Complex.I^2 = -1 := Complex.I_sq
  have hI4 : Complex.I^4 = 1 := by calc
    _=(Complex.I^2)^2:=by ring
    _=1:=by rw [hI2]; norm_num
  fin_cases μ <;> fin_cases ν <;>
    norm_num [actualOldNeutralVectorRead432,actualOldWeylSlot432,
      gammaSpin,Matrix.smul_apply,Fin.sum_univ_two,Complex.I_mul_I,
      Complex.conj_I] <;> ring_nf <;> norm_num [hI2,hI4]

def actualOldNeutralEvenFlip432 (i k:Fin 4):Matrix (Fin 4) (Fin 4) ℂ:=
  Matrix.diagonal (fun a=>if a=i ∨ a=k then (-1:ℂ) else 1)

theorem actualOldNeutralDistinctChar432 (i j:Fin 4)(h:i≠j):
    ∃k:Fin 4,k≠i ∧ k≠j:=by
  revert i j
  decide

theorem actualOldNeutralFlipDiagonal432
    (M:Matrix (Fin 4) (Fin 4) ℂ)
    (h:∀i k:Fin 4,i≠k→Commute M (actualOldNeutralEvenFlip432 i k))
    (i j:Fin 4)(hne:i≠j):M i j=0:=by
  obtain ⟨k,hki,hkj⟩:=actualOldNeutralDistinctChar432 i j hne
  have he:=congrArg (fun B:Matrix (Fin 4) (Fin 4) ℂ=>B i j)
    (h i k hki.symm).eq
  have h1:¬(j=i∨j=k):=by simp [hne.symm,hkj.symm]
  have h2:i=i∨i=k:=Or.inl rfl
  simp [actualOldNeutralEvenFlip432,Matrix.mul_diagonal,Matrix.diagonal_mul,
    h1,h2] at he
  linear_combination he/2

/-- In the actual four-vector read basis, all proper signed
coordinate permutations act through a simultaneous axis
permutation and compensating sign. Once diagonal, the signs
cancel on the diagonal, leaving transitive equality. -/
theorem actualOldNeutralVectorScalar432
    (M:Matrix (Fin 4) (Fin 4) ℂ)
    (hFlip:∀i k:Fin 4,i≠k→Commute M (actualOldNeutralEvenFlip432 i k))
    (hPerm:∀σ:Equiv.Perm (Fin 4),∀i,M (σ i) (σ i)=M i i):
    M=M 0 0 • 1:=by
  ext i j
  by_cases he:i=j
  · subst j
    have h:=hPerm (Equiv.swap 0 i) 0
    simpa [Matrix.one_apply,Equiv.swap_apply_def] using h
  · simp [Matrix.one_apply,he,actualOldNeutralFlipDiagonal432 M hFlip i j he]

theorem actualOldNeutralVectorTwoHistoriesCommute432
    (M N:Matrix (Fin 4) (Fin 4) ℂ)
    (hMF:∀i k:Fin 4,i≠k→Commute M (actualOldNeutralEvenFlip432 i k))
    (hNF:∀i k:Fin 4,i≠k→Commute N (actualOldNeutralEvenFlip432 i k))
    (hMP:∀σ:Equiv.Perm (Fin 4),∀i,M (σ i) (σ i)=M i i)
    (hNP:∀σ:Equiv.Perm (Fin 4),∀i,N (σ i) (σ i)=N i i):
    Commute M N:=by
  rw [actualOldNeutralVectorScalar432 M hMF hMP,
    actualOldNeutralVectorScalar432 N hNF hNP]
  change _ * _ = _ * _
  simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm]

end XuGap
#print axioms XuGap.actualOldNeutralVectorGram432
#print axioms XuGap.actualOldNeutralVectorTwoHistoriesCommute432
