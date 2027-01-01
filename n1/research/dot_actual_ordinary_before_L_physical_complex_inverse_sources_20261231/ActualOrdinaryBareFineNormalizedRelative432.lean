import ActualOrdinaryBareCurvatureRelativeEntry432

/-! The actual normalized direct curvature form is block-diagonal
in the actual aliases, each 4×4 block. The M half-weights
cancel L^4 g_R exactly, so its relative variation costs only
four axis slots per alias, never L^4 aliases. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix

theorem actualOrdinaryBareFineNormalizedEntry432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(p pR:HistMomentum)(hr:∀i,(pR i).im=0)
    (l h:HistAlias step.L)(i j:Fin 4):
    actualOrdinaryBareFineNormalizedBlock432 steps step p pR (.inl (l,i)) (.inl (h,j))=
      if l=h then
        actualHistCurvatureK432 (actualOrdinaryBareDiagonalHistory432 steps)
          (histAliasMomentum step.L p l) i j/
        ((actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L pR l)).re:ℂ)
      else 0:=by
  classical
  unfold actualOrdinaryBareFineNormalizedBlock432 actualOrdinaryAliasMinvRoot432
    actualOrdinaryBareAliasCurvatureBlock432 actualOrdinaryAliasMweight432
  simp only [Matrix.mul_apply,Matrix.diagonal_apply,Finset.sum_ite_eq',Finset.sum_ite_eq,
    Matrix.smul_apply,smul_eq_mul,ite_mul,mul_ite,mul_zero,zero_mul,Sum.elim_inl]
  by_cases h:l=h
  · subst h
    rw [if_pos rfl]
    let g:ℝ:=(actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L pR l)).re
    have hg:0<g:=actualOrdinaryGaugeSiteSymbolRealPositive432 step _
      (by intro d; simp [histAliasMomentum,Complex.div_natCast_im,hr d])
    have hL:0<(step.L:ℝ):=by positivity
    have hs:0<Real.sqrt ((step.L:ℝ)^4*g):=by positivity
    have hs2:((Real.sqrt ((step.L:ℝ)^4*g):ℝ):ℂ)^2=(step.L:ℂ)^4*(g:ℂ):=by
      exact_mod_cast Real.sq_sqrt (show 0≤(step.L:ℝ)^4*g by positivity)
    have hs0:((Real.sqrt ((step.L:ℝ)^4*g):ℝ):ℂ)≠0:=by exact_mod_cast hs.ne'
    field_simp [hs0,hg.ne']
    linear_combination hs2
  · simp [h]

theorem actualOrdinaryBareFineNormalizedCoarseZero432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(p pR:HistMomentum):
    (∀j,actualOrdinaryBareFineNormalizedBlock432 steps step p pR (.inr ()) j=0)∧
    (∀i,actualOrdinaryBareFineNormalizedBlock432 steps step p pR i (.inr ())=0):=by
  constructor <;> intro i <;>
    simp [actualOrdinaryBareFineNormalizedBlock432,actualOrdinaryAliasMinvRoot432,
      actualOrdinaryBareAliasCurvatureBlock432,Matrix.mul_apply,Matrix.diagonal_apply]

theorem actualOrdinaryBareFineNormalizedRelative432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(p:HistMomentum)
    (hp:(fun i=>(p i).re)∈physicalMomentumBox)
    (hδ:actualX0ResidueImagSize432 p≤1)
    (hSmall:actualX0ResidueImagSize432 p<actualBareUniformHWidth432 J κmin/2):
    let pR:=actualX0ResidueRealMomentum432 p
    ActualPhysicalActionSquareBound432
      (actualOrdinaryBareFineNormalizedBlock432 steps step p pR-
        actualOrdinaryBareFineNormalizedBlock432 steps step pR pR)
      (16*(actualOrdinaryBareCurvatureEntryDiffConst432 J κmin)^2*(actualX0ResidueImagSize432 p)^2):=by
  dsimp only
  intro v
  let pR:=actualX0ResidueRealMomentum432 p
  let A:=actualOrdinaryBareFineNormalizedBlock432 steps step p pR-
    actualOrdinaryBareFineNormalizedBlock432 steps step pR pR
  let C:=actualOrdinaryBareCurvatureEntryDiffConst432 J κmin
  let δ:=actualX0ResidueImagSize432 p
  have hr:∀i,(pR i).im=0:=by intro i; simp [pR,actualX0ResidueRealMomentum432]
  have hEntry(l h:HistAlias step.L)(i j:Fin 4):
      ‖A (.inl(l,i)) (.inl(h,j))‖≤if l=h then C*δ else 0:=by
    unfold A
    rw [Matrix.sub_apply,actualOrdinaryBareFineNormalizedEntry432 steps step p pR hr,
      actualOrdinaryBareFineNormalizedEntry432 steps step pR pR hr]
    by_cases hh:l=h
    · subst h
      simp only [if_pos rfl]
      rw [←sub_div,norm_div]
      have hg:0<(actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L pR l)).re:=
        actualOrdinaryGaugeSiteSymbolRealPositive432 step _ (by intro i; simp [histAliasMomentum,Complex.div_natCast_im,hr])
      rw [Complex.norm_of_nonneg hg.le]
      exact (div_le_iff₀ hg).mpr (actualOrdinaryBareCurvatureRelativeEntry432 J steps hA hJ κmin hmin hκ
        step hOdd p hp hδ hSmall l i j)
    · simp [hh]
  have hBlock(l h:HistAlias step.L)(i j:Fin 4)(hh:l≠h):
      A (.inl(l,i)) (.inl(h,j))=0:=by
    have h:=hEntry l h i j
    rw [if_neg hh] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  have hCoarseI:∀j,A (.inr ()) j=0:=by
    intro j; unfold A; rw [Matrix.sub_apply,(actualOrdinaryBareFineNormalizedCoarseZero432 steps step p pR).1,
      (actualOrdinaryBareFineNormalizedCoarseZero432 steps step pR pR).1,sub_self]
  have hCoarseJ:∀i,A i (.inr ())=0:=by
    intro i; unfold A; rw [Matrix.sub_apply,(actualOrdinaryBareFineNormalizedCoarseZero432 steps step p pR).2,
      (actualOrdinaryBareFineNormalizedCoarseZero432 steps step pR pR).2,sub_self]
  have hAction(l:HistAlias step.L)(i:Fin 4):
      (A*ᵥv) (.inl(l,i))=∑j:Fin 4,A (.inl(l,i)) (.inl(l,j))*v (.inl(l,j)):=by
    classical
    unfold Matrix.mulVec dotProduct
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp_rw [hCoarseJ,zero_mul,Finset.sum_const_zero,add_zero]
    rw [Finset.sum_eq_single l]
    · intro b _ hb
      exact Finset.sum_eq_zero (fun j _=>by rw [hBlock l b i j (Ne.symm hb),zero_mul])
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hC:0≤C:=by
    unfold C actualOrdinaryBareCurvatureEntryDiffConst432
    have hM:0≤actualBareUniformMetricUpper432 J κmin:=by
      unfold actualBareUniformMetricUpper432
      have h:=actualBareUniformHRealLowerPositive432 J κmin hmin
      positivity
    obtain ⟨hw,_,_,_⟩:=actualOrdinaryBareUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
    positivity
  have hδ':0≤δ:=by unfold δ actualX0ResidueImagSize432; positivity
  have hrow(l:HistAlias step.L)(i:Fin 4):
      ‖(A*ᵥv) (.inl(l,i))‖^2≤4*(C*δ)^2*(∑j:Fin 4,‖v (.inl(l,j))‖^2):=by
    rw [hAction]
    have h0:‖∑j:Fin 4,A (.inl(l,i)) (.inl(l,j))*v (.inl(l,j))‖≤
        (C*δ)*(∑j:Fin 4,‖v (.inl(l,j))‖):=by
      rw [Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (by simpa using hEntry l l i j) (norm_nonneg _)))
    have hCS:(∑j:Fin 4,‖v (.inl(l,j))‖)^2≤4*(∑j:Fin 4,‖v (.inl(l,j))‖^2):=by
      have h:=Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ:Finset (Fin 4))
        (fun _ _=>by norm_num:0≤(1:ℝ)) (fun j _=>sq_nonneg ‖v (.inl(l,j))‖)
        (fun j _=>by ring_nf)
      simpa using h
    exact (pow_le_pow_left₀ (norm_nonneg _) h0 2).trans (by rw [mul_pow]; nlinarith [hCS])
  have hCoarse:(A*ᵥv) (.inr ())=0:=by simp [Matrix.mulVec,dotProduct,hCoarseI]
  change actualAliasEuclideanNormSq432 (A*ᵥv)≤_
  unfold actualAliasEuclideanNormSq432
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [hCoarse]
  have hs:=Finset.sum_le_sum (fun l (_:l∈Finset.univ)=>Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>hrow l i))
  simp [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at hs
  have hc:0≤16*C^2*δ^2:=by positivity
  exact hs.trans (by nlinarith [mul_nonneg hc (sq_nonneg ‖v (.inr ())‖)])

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryBareFineNormalizedRelative432
