import XuGap.ActualCommonRNBoundedPrimitive
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace BigOperators ComplexConjugate ENNReal
namespace XuGap

theorem actualFreeGramPair_mapped (G:ℕ→ℕ→ℂ) (r:ℕ→ℕ) (a b:ℕ→₀ℂ):
    actualFreeGramPair G (Finsupp.mapDomain r a) (Finsupp.mapDomain r b)=
      actualFreeGramPair (fun i j=>G (r i) (r j)) a b:=by
  unfold actualFreeGramPair
  rw [Finsupp.sum_mapDomain_index]
  · apply Finsupp.sum_congr
    intro i _
    rw [Finsupp.sum_mapDomain_index]
    · intro j
      simp
    · intro j x y
      ring
  · intro i
    simp [Finsupp.sum]
  · intro i x y
    simp only [map_add,add_mul,Finsupp.sum,Finset.sum_add_distrib]

theorem actualFreeGramPair_prefix (G:ℕ→ℕ→ℂ) (a:ℕ→₀ℂ) (n:ℕ)
    (hs:a.support⊆Finset.range n):
    actualFreeGramPair G a a=∑ i:Fin n,∑ j:Fin n,conj (a i)*a j*G i j:=by
  classical
  have he:actualFreeGramPair G a a=∑ i∈Finset.range n,∑ j∈Finset.range n,conj (a i)*a j*G i j:=by
    unfold actualFreeGramPair
    rw [Finsupp.sum_of_support_subset a hs _ (fun i _=>by simp [Finsupp.sum])]
    apply Finset.sum_congr rfl
    intro i _
    exact Finsupp.sum_of_support_subset a hs _ (fun j _=>by simp)
  rw [he]
  symm
  calc
    _ = ∑ i:Fin n,∑ j∈Finset.range n,conj (a i)*a j*G i j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Fin.sum_univ_eq_sum_range (fun j=>conj (a i)*a j*G i j) n
    _ = _ := Fin.sum_univ_eq_sum_range (fun i=>∑ j∈Finset.range n,conj (a i)*a j*G i j) n

variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (B:H→L[ℂ]H) (hB:∀ A,MeasurableSet A→Commute (p A) B)
  (w:ℕ→H) (r:ℕ→ℕ) (hr:∀ i,w (r i)=B (w i))

include hDense hGround hTrans hB hr in
/-- On one conull set, the true roster index map of B preserves the
free Gram radical and has the original bounded norm. No assumed
fiber operator or independent roster image. -/
theorem actualRNPrimitiveFree_ae:
    ∀ᵐ x ∂actualCommonCenterMeasure p P,∀ a:ℕ→₀ℂ,
      let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) x
      (actualFreeGramPair G (Finsupp.mapDomain r a) (Finsupp.mapDomain r a)).re≤
        ‖B‖^2*(actualFreeGramPair G a a).re:=by
  filter_upwards [actualRNBoundedPrimitive_ae p P hDense hGround hTrans B hB w] with x hx
  intro a
  dsimp only
  let n:=a.support.sup id+1
  have hs:a.support⊆Finset.range n:=by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi))
  rw [actualFreeGramPair_mapped,actualFreeGramPair_prefix _ _ n hs,actualFreeGramPair_prefix _ _ n hs]
  simp only [hr]
  exact hx n (fun i=>a i)

#print axioms XuGap.actualFreeGramPair_mapped
#print axioms XuGap.actualRNPrimitiveFree_ae
end XuGap
