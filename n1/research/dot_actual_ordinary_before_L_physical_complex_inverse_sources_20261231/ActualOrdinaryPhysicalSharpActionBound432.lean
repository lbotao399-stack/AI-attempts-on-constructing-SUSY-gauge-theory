import ActualOrdinaryBareFineNormalizedRelative432

/-! Finite physical Euclidean action norm is invariant under
analytic transpose and literal alias permutations. Used only
for actual noise/L0 sharp matrices at reversed momentum. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualPhysicalPairAdjoint432 {I J:Type}[Fintype I][Fintype J]
    (A:Matrix I J ℂ)(v:J→ℂ)(u:I→ℂ):
    actualOrdinaryAliasPair432 v (Aᴴ*ᵥu)=actualOrdinaryAliasPair432 (A*ᵥv) u:=by
  unfold actualOrdinaryAliasPair432 Matrix.mulVec dotProduct
  simp_rw [Matrix.conjTranspose_apply,Finset.mul_sum,map_sum,map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actualPhysicalActionBoundAdjoint432 {I J:Type}[Fintype I][Fintype J]
    (A:Matrix I J ℂ)(C:ℝ)(hC:0≤C)(hA:ActualPhysicalActionSquareBound432 A C):
    ActualPhysicalActionSquareBound432 Aᴴ C:=by
  intro u
  let w:=Aᴴ*ᵥu
  let m:=actualAliasEuclideanNormSq432 w
  have hm:0≤m:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  by_cases hz:m=0
  · rw [hz]; exact mul_nonneg hC (Finset.sum_nonneg (fun i _=>sq_nonneg _))
  · have hmp:0<m:=lt_of_le_of_ne hm (Ne.symm hz)
    have he:(actualOrdinaryAliasPair432 w (Aᴴ*ᵥu)).re=m:=by
      change (actualOrdinaryAliasPair432 w w).re=_
      unfold actualOrdinaryAliasPair432 m actualAliasEuclideanNormSq432
      simp only [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
    rw [actualPhysicalPairAdjoint432] at he
    have hCS:=actualAliasPairCauchySquare432 (A*ᵥw) u
    rw [he] at hCS
    have h:=hCS.trans (mul_le_mul_of_nonneg_right (hA w) (Finset.sum_nonneg (fun j _=>sq_nonneg _)))
    change m≤C*actualAliasEuclideanNormSq432 u
    apply le_of_mul_le_mul_left _ hmp
    nlinarith [h]

theorem actualPhysicalActionBoundTranspose432 {I J:Type}[Fintype I][Fintype J]
    (A:Matrix I J ℂ)(C:ℝ)(hC:0≤C)(hA:ActualPhysicalActionSquareBound432 A C):
    ActualPhysicalActionSquareBound432 Aᵀ C:=by
  intro u
  let ubar:=fun i=>star (u i)
  have he:(Aᵀ*ᵥu)=fun j=>star ((Aᴴ*ᵥubar) j):=by
    funext j
    unfold ubar Matrix.mulVec dotProduct
    simp [Matrix.transpose_apply,Matrix.conjTranspose_apply,map_sum,map_mul]
  rw [he]
  unfold actualAliasEuclideanNormSq432
  simp_rw [norm_star]
  have h:=actualPhysicalActionBoundAdjoint432 A C hC hA ubar
  simpa [actualAliasEuclideanNormSq432,ubar,norm_star] using h

theorem actualPhysicalActionBoundReindex432 {I J I' J':Type}
    [Fintype I][Fintype J][Fintype I'][Fintype J']
    (e:I'≃I)(f:J'≃J)(A:Matrix I J ℂ)(C:ℝ)
    (hA:ActualPhysicalActionSquareBound432 A C):
    ActualPhysicalActionSquareBound432 (fun i j=>A (e i) (f j)) C:=by
  intro v
  let w:=fun j=>v (f.symm j)
  have he:(fun i j=>A (e i) (f j))*ᵥ v=fun i=>(A*ᵥw) (e i):=by
    funext i
    unfold Matrix.mulVec dotProduct w
    exact Fintype.sum_equiv f _ _ (fun j=>by simp)
  rw [he]
  unfold actualAliasEuclideanNormSq432
  rw [e.sum_comp]
  have hw:(∑j:J,‖w j‖^2)=∑j:J',‖v j‖^2:=by unfold w; exact f.symm.sum_comp _
  exact (hA w).trans_eq (by unfold actualAliasEuclideanNormSq432; rw [hw])

def actualOrdinaryAliasJointNegEquiv432 (step:ActualOrdinaryHistoryStep):
    Equiv.Perm (ActualOrdinaryAliasJointIndex432 step):=
  Equiv.sumCongr ((actualOrdinaryNegativeAliasEquiv432 step).prodCongr (Equiv.refl (Fin 4)))
    (Equiv.refl Unit)

theorem actualOrdinaryAliasJointNegEquivRead432 (step:ActualOrdinaryHistoryStep)
    (j:ActualOrdinaryAliasJointIndex432 step):
    actualOrdinaryAliasJointNegEquiv432 step j=actualOrdinaryAliasJointNeg432 step j:=by
  rcases j with j|u
  · rfl
  · cases u; rfl

theorem actualOrdinaryAliasMweightReverse432 (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)
    (p:HistMomentum)(j:ActualOrdinaryAliasJointIndex432 step):
    actualOrdinaryAliasMweight432 step (-p) (actualOrdinaryAliasJointNeg432 step j)=
      actualOrdinaryAliasMweight432 step p j:=by
  rcases j with ⟨l,i⟩|u
  · simp only [actualOrdinaryAliasMweight432,actualOrdinaryAliasJointNeg432,Sum.elim_inl]
    rw [actualOrdinaryAliasReverseMomentum432 step hOdd,
      actualOrdinaryGaugeSiteSymbolDelta432,actualOrdinaryGaugeSiteSymbolDelta432,actualHistDeltaEven432]
  · rfl

theorem actualOrdinaryNoiseNormalizedLeftReindex432 (step:ActualOrdinaryHistoryStep)
    (hOdd:step.L%2=1)(p pR:HistMomentum):
    actualOrdinaryNoiseNormalizedLeft432 step p pR=
      fun j i=>(actualOrdinaryNoiseNormalizedRight432 step (-p) (-pR))ᵀ
        (actualOrdinaryAliasJointNegEquiv432 step j) i:=by
  classical
  ext j i
  unfold actualOrdinaryNoiseNormalizedLeft432 actualOrdinaryNoiseNormalizedRight432
    actualOrdinaryAliasMinvRoot432 actualOrdinaryAliasNoiseSharp432
  simp [Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply,
    actualOrdinaryAliasJointNegEquivRead432,actualOrdinaryAliasMweightReverse432 step hOdd,mul_comm]

theorem actualOrdinaryL0NormalizedLeftReindex432 (step:ActualOrdinaryHistoryStep)
    (hOdd:step.L%2=1)(p pR:HistMomentum):
    actualOrdinaryL0NormalizedLeft432 step p pR=
      fun j h=>(actualOrdinaryL0NormalizedRight432 step (-p) (-pR))ᵀ
        (actualOrdinaryAliasJointNegEquiv432 step j) (actualOrdinaryNegativeAliasEquiv432 step h):=by
  classical
  ext j h
  unfold actualOrdinaryL0NormalizedLeft432 actualOrdinaryL0NormalizedRight432
    actualOrdinaryAliasMinvRoot432 actualOrdinaryAliasL0Sharp432
  simp [Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply,
    actualOrdinaryAliasJointNegEquivRead432,actualOrdinaryAliasMweightReverse432 step hOdd,
    actualOrdinaryNegativeAliasEquiv432,mul_comm]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalActionBoundTranspose432
#print axioms Step17Source.Occupied.Marked.actualOrdinaryL0NormalizedLeftReindex432
