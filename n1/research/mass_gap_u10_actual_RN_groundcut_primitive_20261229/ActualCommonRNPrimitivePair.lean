import XuGap.ActualCommonRNPrimitiveAdjoint
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace BigOperators ComplexConjugate
namespace XuGap
theorem actualFreeGramPair_mapLeft (G:ℕ→ℕ→ℂ) (r:ℕ→ℕ) (a b:ℕ→₀ℂ):
    actualFreeGramPair G (Finsupp.mapDomain r a) b=
      actualFreeGramPair (fun i j=>G (r i) j) a b:=by
  unfold actualFreeGramPair
  rw [Finsupp.sum_mapDomain_index]
  · intro i
    simp [Finsupp.sum]
  · intro i x y
    simp only [map_add,add_mul,Finsupp.sum,Finset.sum_add_distrib]

theorem actualFreeGramPair_mapRight (G:ℕ→ℕ→ℂ) (r:ℕ→ℕ) (a b:ℕ→₀ℂ):
    actualFreeGramPair G a (Finsupp.mapDomain r b)=
      actualFreeGramPair (fun i j=>G i (r j)) a b:=by
  unfold actualFreeGramPair
  apply Finsupp.sum_congr
  intro i _
  rw [Finsupp.sum_mapDomain_index]
  · intro j
    simp
  · intro j x y
    ring

theorem actualGramFiberPrimitive_adjointPair
    (G:ℕ→ℕ→ℂ)
    (hH:∀ i j,conj (G i j)=G j i)
    (hP:∀ n:ℕ,∀ a:Fin n→ℂ,0≤(∑ i,∑ j,conj (a i)*a j*G i j).re)
    (r s:ℕ→ℕ) (C D:ℝ) (hC:0≤C) (hD:0≤D)
    (hB:∀ a:ℕ→₀ℂ,(actualFreeGramPair G (Finsupp.mapDomain r a) (Finsupp.mapDomain r a)).re≤
      C^2*(actualFreeGramPair G a a).re)
    (hA:∀ a:ℕ→₀ℂ,(actualFreeGramPair G (Finsupp.mapDomain s a) (Finsupp.mapDomain s a)).re≤
      D^2*(actualFreeGramPair G a a).re)
    (hPair:∀ i j,G (r i) j=G i (s j)):
    letI:=actualGramFiberNorm G hH hP
    letI:=actualGramFiberInner G hH hP
    ∀ u v,
      ⟪actualGramFiberPrimitive G hH hP r C hC hB u,v⟫_ℂ=
        ⟪u,actualGramFiberPrimitive G hH hP s D hD hA v⟫_ℂ:=by
  letI:=actualGramFiberNorm G hH hP
  letI:=actualGramFiberInner G hH hP
  let T:=actualGramFiberPrimitive G hH hP r C hC hB
  let R:=actualGramFiberPrimitive G hH hP s D hD hA
  intro u v
  change ⟪T u,v⟫_ℂ=⟪u,R v⟫_ℂ
  have hd:=actualGramFiber_dense G hH hP
  refine hd.induction_on u ?_ ?_
  · apply isClosed_eq <;> fun_prop
  · intro a
    refine hd.induction_on v ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro b
      dsimp [T,R]
      rw [actualGramFiberPrimitive_word,actualGramFiberPrimitive_word,
        actualGramFiber_read,actualGramFiber_read,
        actualFreeGramPair_mapLeft,actualFreeGramPair_mapRight]
      congr 1
      funext i j
      exact hPair i j

#print axioms XuGap.actualFreeGramPair_mapLeft
#print axioms XuGap.actualFreeGramPair_mapRight
#print axioms XuGap.actualGramFiberPrimitive_adjointPair
end XuGap
